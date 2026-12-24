// The figures on the boards, and the commentators at work: lines with live figures, and the choice of what to say from
// script.js. Everything said as a fact about the search comes from the controller's answer or the ledger; laps and
// overtakes are a show, and their pace is the measured node rate. A line is a string, an exchange an array.

import { big, bigWords, pl } from './telemetry.js';
import { SPOTTED, SCENES, DUELS, WEATHER, BETS, BANTER, QUIPS, SMASH, stunt } from './script.js';

const nf = n => Math.round(n).toLocaleString('en');
const span = h => (h < 1 ? 'under an hour' : h < 48 ? pl(Math.round(h), 'hour') : pl(Math.round(h / 24), 'day'));
const shuffle = a => a.filter(Boolean).sort(() => Math.random() - .5), pick = (...a) => shuffle(a)[0];

/** facts: { camp, unit, total, verified, vms, nodes, perDay, eta, activeCamp, queue, steps, targets, cars, forks, paused, radio } */
export function boards(f) {
  const out = [], add = (ok, large, small) => { if (ok) out.push({ big: large, small }); };
  const pc = f.total ? 100 * f.verified / f.total : 0, done = f.queue.filter(q => q.state === 'done').length, next = f.queue.find(q => q.state === 'queued');
  add(f.total, `${pc.toFixed(pc > 0 && pc < 100 ? 1 : 0)}%`, `of ${f.camp} verified`);
  add(f.nodes > 0, big(f.nodes), 'search nodes visited');
  add(f.vms > 0, nf(f.vms), 'VMs computing right now');
  add(f.total && f.total > f.verified, nf(f.total - f.verified), `${f.unit}s to go in ${f.camp}`);
  add(f.perDay > 0, nf(f.perDay), `${f.unit}s in the last day`);
  add(f.eta > 0, span(f.eta), `left in ${f.activeCamp} at this pace`);
  add(f.cars.length, String(f.cars.length), f.cars.length === 1 ? 'run on track' : `runs on track, ${pl(f.forks, 'fork')}`);
  const quick = f.cars.filter(c => c.rate > 0).sort((a, b) => b.rate - a.rate)[0];
  add(quick, quick && nf(quick.rate), quick && `knodes/s, fastest: ${quick.owner}`);
  add(f.queue.length > 1, `${done} of ${f.queue.length}`, 'campaigns verified');
  add(next, next && next.id, 'is next in the queue');
  add(f.targets, String(f.targets), `knots under test at ${f.steps} steps`);
  add(true, '3 steps', 'to put your own fork on track');
  return out;
}

/** How long a line stays up, in milliseconds. */
export const lineMs = text => 1300 + text.length * 46;

export function commentary(f) {
  const pc = f.total ? (100 * f.verified / f.total).toFixed(1) : null, unit = `${f.unit}s`;
  const rated = f.cars.filter(c => c.rate > 0).sort((a, b) => b.rate - a.rate), quick = rated[0], slow = rated.length > 1 && rated[rated.length - 1], begun = f.cars.filter(c => c.started).sort((a, b) => b.share - a.share), lead = begun[0], close = begun.find(c => c.share > .95 && c.share < 1);
  const done = f.queue.filter(q => q.state === 'done'), next = f.queue.find(q => q.state === 'queued'), per = c => Math.floor(c.share * 100);
  const report = c => (!c.started ? `${c.owner} has yet to report a first checkpoint.` : pick(`${c.owner} has reported ${c.label}.`, `${c.label} in the book for ${c.owner}.`, `${c.owner}, ${per(c)} percent of the slice done.`));
  return {
    /** Lines that open a shot. */
    shots(kind, c, other) {
      if (kind === 'wide') return [pick(
        f.cars.length ? `${pl(f.cars.length, 'car')} out there, and every metre of that tarmac is a pile of lattice paths to check.` : 'An empty track for now. The next hand-out will change that.',
        pc !== null && `White tarmac is verified: ${pc} percent of ${f.camp}. Dark blue is still to come.`,
        lead && `${lead.owner} leads on work done, ${per(lead)} percent of the slice reported.`,
        'From up here you can see it: over, under, over, under, over, under. A trefoil.',
        f.cars.length > 1 && 'The whole field from the air. Smile, you are being verified.',
        'The view from the helicopter. We do not have a helicopter. Do not ask.', 'Up we go. Everybody looks so small. Even the duck.', 'The full circuit. If you squint, it is a pretzel. If you do not squint, it is still a pretzel.')];
      if (!c) return [];
      if (kind === 'onboard') return [pick(`Climb aboard with ${c.owner}.`, `Now we ride with ${c.owner}.`, `Here is the view from the ${c.owner} car.`, `Seat belts on, we are in with ${c.owner}.`, `Room for one more in the ${c.owner} car.`, `Hands and feet inside the lattice, please. This is ${c.owner}.`, `Shotgun! We are in the front with ${c.owner}.`, `Do not touch anything. This is ${c.owner}'s car.`),
        pick(c.rate > 0 && `${nf(c.rate)} thousand nodes a second on the wheel.`, 'Keep an eye on the boards and the road. They carry the live figures.', `${c.lit} of ${c.lights} ${c.unit || 'VMs'} have finished. That is the row of lights on the wheel.`, report(c))];
      if (kind === 'duel' && other) return Math.random() < .35 && other.rate > 0 && c.rate > other.rate ? [`${c.owner} is hunting down ${other.owner}, ${nf(c.rate)} thousand nodes a second against ${nf(other.rate)}.`, 'The numbers do not lie. The numbers do not even blink.'] : c.owner === other.owner ? [`${c.owner} is chasing ${c.owner}.`, 'Same garage, two cars. Breakfast will be tense.'] : pick(...DUELS)(c.owner, other.owner);
      if (kind === 'chase' || kind === 'heli') return [`${report(c)}${c.camp ? pick(` Campaign ${c.camp}.`, ` That is on ${c.camp}.`, '') : ''}`.trim()];
      return [];
    },
    /** The dialogue of a cutscene, one version of it. */
    scene(id, star, rival) { return pick(...SCENES[id]({ star: star?.owner || 'the course car', rival: rival?.owner || 'the shadow', rate: nf(star?.rate || 0), share: star ? per(star) : 0, report: star?.started ? star.label : 'nothing yet, it has only just begun', lights: star ? `${star.lit} of ${star.lights} lights` : 'no lights' })); },
    weather: mood => (WEATHER[mood] ? pick(...WEATHER[mood]) : null),
    /** null in an exchange: the last speaker goes on. */
    bet: (kind, a, b, tally) => [...pick(...BETS[kind])(a.owner, b.owner), ...(kind === 'open' ? [] : [null, BETS.tally(tally)])],
    pass: (a, b) => (a.owner === b.owner ? `${a.owner} overtakes ${b.owner}. Yes, itself. We checked.` : pick(`${a.owner} goes past ${b.owner}! ${nf(a.rate)} thousand nodes a second will do that.`, `And ${b.owner} has to let ${a.owner} through.`, `${a.owner} takes the place from ${b.owner} on pure node rate.`, `${b.owner} looks left, and ${a.owner} is already on the right.`, `Clean move from ${a.owner}. No crossing changes.`, `${a.owner} was behind ${b.owner}. Was.`, `Goodbye ${b.owner}, says ${a.owner}, politely, at speed.`,
      [`${a.owner} is through on ${b.owner}!`, 'Did you see the little wave?', 'That was the rear wing.', 'It was a wave to me.'], `${a.owner} past ${b.owner}! Somebody update the partial order!`)),
    stunt: (kind, c) => pick(...stunt(kind, c?.owner)),
    /** Something on the road: when it comes in sight ('ahead') and when it is hit ('hit'). */
    smash: (id, c, when, other) => (SMASH[id]?.[when] ? pick(...SMASH[id][when].map(f => f(c?.owner, other?.owner))) : null),
    spotted: id => (SPOTTED[id] ? pick(...SPOTTED[id]) : null),
    /** Something to say when nothing happens: a figure, a quip or an exchange. */
    chat() {
      const figures = [
        quick && `${quick.owner} is the quickest today, ${nf(quick.rate)} thousand nodes a second.`,
        slow && slow.owner !== quick.owner && `${slow.owner} takes the scenic route at ${nf(slow.rate)} thousand nodes a second. Every node counts the same.`,
        close && `${close.owner} is almost home, ${(Math.floor(close.share * 1000) / 10).toFixed(1)} percent of the slice reported.`,
        f.nodes > 0 && `${bigWords(f.nodes)} search nodes so far. Somebody has to count them.`, f.nodes > 0 && [`${bigWords(f.nodes)} nodes.`, 'I lost count at seven.'],
        f.vms > 0 && `${nf(f.vms)} virtual machines are pushing these cars along, all of them GitHub's.`, f.vms > 0 && [`${nf(f.vms)} virtual machines at work.`, 'And not one of them has asked for a day off.'],
        f.perDay > 0 && `${nf(f.perDay)} ${unit} went into the ledger in the last day.`,
        f.eta > 0 && `At this pace ${f.activeCamp} has ${span(f.eta)} left to run.`, f.eta > 0 && ['Are we nearly there?', `${span(f.eta).replace(/^./, x => x.toUpperCase())}, at this pace. Stop asking.`],
        f.total > f.verified && f.verified > 0 && `${nf(f.total - f.verified)} ${unit} still stand between ${f.camp} and the flag.`,
        done.length > 1 && `${done.length} campaigns are in the bag, up to ${done[done.length - 1].id}.`, next && `${next.id} is next out of the pit lane.`,
        f.targets && `${f.targets} knots are under test at ${f.steps} steps. If no path ties one, that knot needs more steps.`,
        f.forks > 0 && f.cars.length > f.forks && `${pl(f.forks, 'fork')}, ${f.cars.length} cars. Some of these volunteers have a garage.`,
        f.paused && 'Race control has paused the hand-out for now.', ...f.radio.map(r => `From race control: ${r}`),
      ].filter(Boolean);
      const r = Math.random(); return shuffle(r < .3 ? figures : r < .58 ? QUIPS : BANTER).concat(shuffle([...figures, ...QUIPS, ...BANTER]));
    },
  };
}
