(function () {
  'use strict';

  function shouldLeaveMount(bot, mount, objective, time, grenade) {
    if (grenade) return true;
    const idle = time - bot.mountLastContact;
    if (bot.health < 35 && bot.suppressedUntil > time) return true;
    if (idle < 8) return false;
    // Coastal crews stay through the approach. Quiet guns can release their crews once the front moves.
    const frontDistance = Math.hypot(objective.x - mount.x, objective.z - mount.z);
    const frontMoved = objective.owner === bot.team && frontDistance > 46;
    return frontMoved && idle >= (mount.bunker ? 46 : 22) ||
      idle >= (mount.bunker ? 76 : 38) && (!mount.bunker || frontDistance > 40);
  }

  function canClaimMount(bot, mount, objective, time, assignedCrew) {
    if (bot.health < 42 || bot.mountReadyAt > time || bot.suppressedUntil > time) return false;
    if (bot.mgCrew != null && !assignedCrew) return false;
    if (bot.team !== mount.owner || assignedCrew || time < 30) return true;
    return objective.owner !== bot.team || Math.hypot(objective.x - mount.x, objective.z - mount.z) < 68;
  }

  function nearestTrench(bot, trenches, reach, distanceSquared, maxRearward = Infinity) {
    let best = null;
    let closest = reach ** 2;
    for (const trench of trenches) {
      const vertical = !!trench.vertical;
      const along = vertical
        ? ((bot.z - trench.z) + (bot.x - trench.x) * trench.slope) / (1 + trench.slope ** 2)
        : ((bot.x - trench.x) + (bot.z - trench.z) * trench.slope) / (1 + trench.slope ** 2);
      const half = trench.length - 3.8;
      const offset = Math.max(-half, Math.min(half, along));
      if (!vertical) {
        const z = trench.z + offset * trench.slope;
        if (z - bot.z > maxRearward) continue;
      }
      const zigzag = 1 - Math.abs(((offset + 24) % 12 + 12) % 12 - 6) / 3;
      const perp = offset * trench.slope + zigzag * (trench.slope ? .92 : 1.35);
      const x = vertical ? trench.x + perp : trench.x + offset;
      const z = vertical ? trench.z + offset : trench.z + perp;
      const distance = distanceSquared(bot.x, bot.z, x, z);
      if (distance < closest) {
        best = trench;
        closest = distance;
      }
    }
    return best;
  }

  function assessSector(line, controlled, attacking) {
    const { friendly, suppressed, contacts, recentEnemies, losingGround } = line;
    const underFire = suppressed >= Math.max(2, friendly * .34);
    const knownEnemies = attacking ? line.enemyReports : recentEnemies;
    const outnumbered = knownEnemies >= 3 && friendly < knownEnemies * .72;
    if (underFire || outnumbered) return 'regroup';
    if (controlled && !losingGround) return 'hold';
    return contacts >= 2 || recentEnemies >= 1.5 ? 'engage' : 'advance';
  }

  function updateSectorOrder(line, controlled, attacking = false) {
    const next = assessSector(line, controlled, attacking);
    if (line.pendingMode === next) line.modeChecks++;
    else {
      line.pendingMode = next;
      line.modeChecks = 1;
    }
    const pressureCleared = attacking && line.mode === 'regroup' && line.enemyReports === 0;
    if (next === line.mode || line.modeChecks < (next === 'regroup' || pressureCleared ? 1 : 2)) return false;
    line.mode = next;
    return true;
  }

  function sectorDemand(line, controlled) {
    const missing = Math.max(0, line.recentEnemies + line.suppressed * .35 - line.friendly);
    const pressure = line.mode === 'regroup' ? 1.15 : 0;
    const priority = controlled ? (line.losingGround ? 2.4 : .35) : 1.65;
    return priority + pressure + Math.min(2.2, missing * .16);
  }

  function squadMovement(bot, time, target, order) {
    if (bot.reloadUntil || bot.suppressedUntil > time) return 'cover';
    if (!target || order === 'regroup' || order === 'withdraw' || order === 'advance') return 'move';
    if (order === 'hold') return 'stand';
    const squad = bot.fieldSquad || bot.squad;
    const movingPair = Math.floor((time + (squad.number ?? squad.index) * .31) / 2.1) % 2;
    if (movingPair === (bot.fieldSlot ?? bot.slot) % 2) return 'move';
    const needsSupport = squad.members.some(mate =>
      mate.health > 31 && !mate.landing && !mate.reloadUntil && mate.gunnerMount == null &&
      mate.claimMount == null && mate.suppressedUntil <= time && (mate.fieldSlot ?? mate.slot) % 2 === movingPair &&
      (mate.x - bot.x) ** 2 + (mate.z - bot.z) ** 2 < 22 ** 2);
    return needsSupport ? 'stand' : 'move';
  }

  const JOIN_RADIUS = 19, KEEP_RADIUS = 28, MERGE_RADIUS = 21, MIN_MEMBERS = 3;
  const distance = (a, b) => (a.x - b.x) ** 2 + (a.z - b.z) ** 2;

  function canJoinFieldSquad(bot) {
    return bot.health > 0 && !bot.landing && !bot.commander &&
      !bot.hqGuard && !bot.outpostPost && !bot.garrison && bot.mgCrew == null && bot.gunnerMount == null &&
      bot.claimMount == null && !bot.repairMount && !bot.breachHold && !bot.portableSetup;
  }

  function centerSquad(squad) {
    let x = 0, z = 0;
    for (const bot of squad.members) { x += bot.x; z += bot.z; }
    squad.x = x / squad.members.length;
    squad.z = z / squad.members.length;
  }

  function updateFieldSquads(bots, teams, nextNumber, time) {
    for (let team = 0; team < teams.length; team++) {
      const active = [], grid = new Map(), assigned = new Set(), intact = [];
      const cellKey = (x, z) => x + z * 4096;
      for (const bot of bots) {
        if (bot.team !== team) continue;
        bot.fieldSquad = null;
        bot.fieldSlot = null;
        if (!canJoinFieldSquad(bot)) continue;
        active.push(bot);
        const key = cellKey(Math.floor(bot.x / JOIN_RADIUS), Math.floor(bot.z / JOIN_RADIUS));
        if (!grid.has(key)) grid.set(key, []);
        grid.get(key).push(bot);
      }
      function recruit(center) {
        const nearby = [];
        const cx = Math.floor(center.x / JOIN_RADIUS), cz = Math.floor(center.z / JOIN_RADIUS);
        for (let z = cz - 1; z <= cz + 1; z++) for (let x = cx - 1; x <= cx + 1; x++) {
          for (const bot of grid.get(cellKey(x, z)) || []) {
            if (!assigned.has(bot) && distance(center, bot) <= JOIN_RADIUS ** 2) nearby.push(bot);
          }
        }
        return nearby;
      }
      function claim(members) {
        for (const member of members) assigned.add(member);
      }
      const live = new Set(active);
      for (const squad of teams[team]) {
        const remaining = squad.members.filter(bot => live.has(bot));
        if (remaining.length < MIN_MEMBERS) { squad.active = false; continue; }
        // Keep the main body when a few members scatter or respawn far away.
        squad.members = remaining;
        centerSquad(squad);
        const anchor = remaining.reduce((closest, bot) =>
          distance(squad, bot) < distance(squad, closest) ? bot : closest);
        const stayed = remaining.filter(bot => distance(anchor, bot) <= KEEP_RADIUS ** 2);
        squad.members = stayed;
        if (stayed.length < MIN_MEMBERS) { squad.active = false; continue; }
        centerSquad(squad);
        claim(stayed);
        intact.push(squad);
      }
      intact.sort((a, b) => b.members.length - a.members.length || a.number - b.number);
      for (let i = 0; i < intact.length; i++) {
        const squad = intact[i];
        if (!squad.active) continue;
        // Check nearby groups by their centers, then limit the spread of the combined roster.
        for (let j = i + 1; j < intact.length; j++) {
          const other = intact[j];
          if (!other.active || distance(squad, other) > MERGE_RADIUS ** 2) continue;
          const count = squad.members.length + other.members.length;
          const center = {
            x: (squad.x * squad.members.length + other.x * other.members.length) / count,
            z: (squad.z * squad.members.length + other.z * other.members.length) / count,
          };
          if ([squad, other].some(group => group.members.some(bot => distance(center, bot) > KEEP_RADIUS ** 2))) continue;
          squad.members.push(...other.members);
          squad.x = center.x;
          squad.z = center.z;
          if (other.order && (!squad.order || other.order.issued > squad.order.issued)) squad.order = other.order;
          if (other.contact && (!squad.contact || other.contact.time > squad.contact.time)) squad.contact = other.contact;
          other.active = false;
          other.mergedInto = squad;
        }
      }
      const squads = intact.filter(squad => squad.active);
      for (const squad of squads) {
        const recruits = recruit(squad);
        squad.members.push(...recruits);
        claim(recruits);
      }
      for (const bot of active) {
        if (assigned.has(bot)) continue;
        const members = recruit(bot);
        if (members.length < MIN_MEMBERS) continue;
        claim(members);
        squads.push({team, number: nextNumber[team]++, members, active: true, leader: null, order: null});
      }
      for (const squad of squads) {
        centerSquad(squad);
        if (!squad.members.includes(squad.leader)) {
          const leadership = bot => bot.health - Math.sqrt(distance(squad, bot)) * 2 - (bot.suppressedUntil > time ? 22 : 0);
          squad.leader = squad.members.reduce((best, bot) => leadership(bot) > leadership(best) ? bot : best);
        }
        squad.members.sort((a, b) => Number(b === squad.leader) - Number(a === squad.leader) || a.id - b.id);
        squad.members.forEach((bot, index) => {
          bot.fieldSquad = squad;
          bot.fieldSlot = index;
        });
      }
      teams[team] = squads;
    }
  }

  window.NormandySoldierDecisions = Object.freeze({
    shouldLeaveMount, canClaimMount, nearestTrench, updateSectorOrder, sectorDemand, squadMovement,
    canJoinFieldSquad, updateFieldSquads,
  });
})();
