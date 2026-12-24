// The figures on the boards and the words of the two commentators. Everything said as a fact comes from the
// controller's answer or the ledger; laps and overtakes are a show, and their pace is the measured node rate.
// A line is a string; an exchange is an array that the two say in turn.

import { big, bigWords, pl } from './telemetry.js';

const nf = n => Math.round(n).toLocaleString('en');
const span = h => (h < 1 ? 'under an hour' : h < 48 ? pl(Math.round(h), 'hour') : pl(Math.round(h / 24), 'day'));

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

/** What they say when the car goes past something. */
export const SPOTTED = {
  unknot: ['Unknot parking only. The unknot is a plain loop, so it fits in any space.', ['Is that space taken?', 'Reserved for the unknot. It never turns up tangled.']],
  moves: ['Three warning signs: twist, poke and slide. Those are the Reidemeister moves. They change the drawing, never the knot.', ['Twist, poke, slide. Is that a dance?', 'It is Reidemeister. So, for some people, yes.']],
  midwalk: ['Mind the midwalk! The DMON in PanDMONium is the Dynamic Midwalk Obligation Neutralizer.', ['Midwalk crossing ahead.', 'Obligations will be neutralised. Dynamically.']],
  lean: ['Lean corner. In Lean, "sorry" marks a gap in a proof, so nobody apologises here.', ['The sign at Lean corner is crooked.', 'It is leaning. Please keep up.']],
  limit: ['Limit 24. You need at least 24 steps to tie a trefoil on the lattice. 23 gets you a fine and an unknot.', ['Limit 24. Kilometres an hour?', 'Steps. We measure everything in steps here.']],
  balloon: ['There is the balloon, a trefoil in 24 unit steps. So is this circuit, if you follow the bridges.', ['Who tied that balloon?', 'Somebody with exactly 24 steps to spare.']],
  pretzel: ['A flying pretzel! Pretzel knots are a real family. This one is mostly salt.', ['Did a pretzel just go by?', 'Mathematically, yes. Nutritionally, also yes.']],
  stand: ['A full grandstand today, and there goes the wave.', ['The crowd is doing the wave.', 'Amplitude looks good. Phase could be better.'], 'Listen to that crowd. Or do not, there is no sound.'],
  snail: ['On your side of the road: brute force. It will get there. It checks everything.', ['Has the snail moved since last lap?', 'It is being exhaustive.'], 'The snail is called Brute Force, and it has never missed a case.'],
  duck: ['A very large rubber duck. Explain your bug to it and drive on.', ['That duck is enormous.', 'So are the bugs, some weeks.'], 'The duck has heard about your code. The duck is disappointed.'],
  mug: ['A coffee mug and a doughnut. To a topologist, two of the same.', ['Which one is the mug?', 'Wrong question in this company.'], 'Somebody once dunked the mug in the doughnut. Nobody could prove otherwise.'],
  mobius: ['A Mobius strip, one side only. The painter was paid half.', ['Which side of the Mobius strip are we on?', 'The side.']],
  cows: ['Cows by the road. Contented, connected, orientable.', ['Are the cows part of the search?', 'They declined the App. They did take the free grass.'], 'Assume a spherical cow. Those are not. Physics can wait.'],
  gantrycow: ['There is a cow on the gantry.', ['There is a cow on the gantry.', 'There is always a cow on the gantry.'], 'How did it get up there? We have a proof that it exists, but it is not constructive.'],
  gordian: ['The Gordian knot, sword included. The sign says do not cut. Read the sign, Alexander.', ['Somebody left a sword in that knot.', 'That is one way to change the crossing number.']],
  ufo: ['Do not adjust your set. That cow is being abducted.', ['They are taking the cow again.', 'They put it back every time. Nobody knows why.'], 'Unidentified flying object. Identified cow.'],
  nessie: ['Something in that lake. The sign says: not a knot. With both ends free, the sign is right.', ['Is that Nessie?', 'Two loops and a head. I would call it an open curve.']],
  works: ['Roadworks. Somebody found last year\'s Christmas lights.', ['What are they digging up?', 'A cable. It went in straight. They never come out straight.']],
  penguins: ['Penguins on the verge, in single file and in good order. A total order, in fact.', ['Penguins?', 'Linux users. Every runner here has one.'], 'Nine penguins marching. No collisions so far. A well-behaved queue.'],
  dish: ['The big dish is listening for GitHub webhooks.', ['What does the dish pick up?', 'Signed attestations, and a little jazz.']],
  totem: ['A stack of lattice cubes, wobbling. Somebody skipped the base case.', ['Will that tower fall?', 'Not by induction.']],
  fans: ['The fans have brought signs. Some of them are even true.', ['Can you read that sign?', 'I can. I wish I had not.'], 'Best-informed fans in motor sport. Worst puns.'],
};

const STUNT = {
  spin: n => [`${n} spins right round! A full turn, and the knot type is unchanged.`, `A pirouette from ${n}. Completely unnecessary. Beautiful.`, `${n} goes round once and carries on. That is a Reidemeister one, if I ever saw it.`],
  wheelie: n => [`${n} pulls a wheelie! Two wheels fewer, same node rate.`, `Nose up for ${n}. The stewards are looking the other way.`, `${n} is showing us the underside. Very well verified, that underside.`],
  hop: n => [`${n} takes off! For a moment there, no contact with the lattice.`, `Air under ${n}! And back down on the integers.`, `A hop from ${n}. One unit step, straight up.`],
  cubes: () => ['It is raining lattice cubes!', 'Cube shower over the circuit. Unit volume, light winds.', 'Somebody has dropped the lattice.'],
};

const BANTER = [
  ['How many steps does a trefoil need?', '24. Same answer as last lap.'],
  ['Could it be 23?', 'It could not. Somebody checked. That is the whole job.'],
  ['What happens if we find a shorter one?', 'Then it was a very good day and a long paper.'],
  ['What do the drivers eat?', 'Closed paths. By the billion.'],
  ['Who is steering?', 'A depth-first search.'],
  ['Is this racing or mathematics?', 'Yes.'],
  ['I had a rope trick to show you.', 'Is it a knot?', 'I am afraid not.'],
  ['Why do the roads cross?', 'To get to the other side. Then under it, then over it again.'],
  ['Lovely bridge.', 'Take it away and the whole circuit falls apart into a loop.'],
  ['Do we ever run out of paths?', 'That is the plan.'],
  ['What is in the trophy cabinet?', 'Lower bounds, mostly.'],
  ['Any pit stops today?', 'A checkpoint now and then. No tyres, all ledger.'],
  ['Have you read the rulebook?', 'It is written in Lean. It read me.'],
  ['Which way up is this knot?', 'It does not mind.'],
  ['Did you tie your shoes this morning?', 'One of them. The other is a conjecture.'],
  ['What is the fastest way round?', 'There is one way round. That is what makes it a knot.'],
  ['My headphones are in a knot.', 'Then join the ends and send us the length.'],
  ['Will there be a podium?', 'There will be a commit.'],
  ['How is the weather?', 'Cubic, with a chance of pretzels.'],
  ['Did that car just drive under itself?', 'Not yet. Give it half a lap.'],
];

const QUIPS = [
  'The laps are for show. The paint on the track is the real progress.',
  'Every result comes back signed by GitHub. No signature, no points.',
  'You could be on this grid. Fork, switch on Actions, install the App.',
  'Actions minutes on a public repository are free, so nobody here is paying for fuel.',
  'Lovely weather for an exhaustive search.',
  'Follow the road over and under its bridges and you have tied a trefoil. This circuit is a knot.',
  'No driver has ever turned the wheel here. It is all lattice paths under the bonnet.',
  'Turn left, turn right, go up, go down. On the lattice there is nothing else to do.',
  'If you can untie this circuit without cutting it, please write to us. Then check your work.',
  'Nobody retires in this race. They time out.',
  'The safety car today is a proof assistant.',
  'I have been told not to say that it is getting knotty out there.',
  'Three crossings on this circuit. Take away one and you could pull it straight.',
  'A closed path of odd length? Not on this lattice. You always come home in an even number of steps.',
  'Some say the stewards read every node. The stewards are a script, so yes.',
  'Somewhere out there is a path nobody has looked at. Not for much longer.',
  'Overtaking on the bridge is allowed. Overtaking through the bridge is not.',
  'A reminder to spectators: please do not feed the search.',
  'Tyres are fine, fuel is fine, crossing number is three.',
  'That corner has claimed many a self-avoiding walk.',
  'In this sport the winner is whoever finds nothing, thoroughly.',
  'We go again. We always go again. It is a closed curve.',
  'The fans want drama. The fans will get lower bounds.',
  'If it looks easy, you are looking at the unknot.',
  'There is no shortcut on this circuit. That is rather the point of the paper.',
];

export function commentary(f) {
  const pc = f.total ? (100 * f.verified / f.total).toFixed(1) : null, unit = `${f.unit}s`;
  const shuffle = a => a.filter(Boolean).sort(() => Math.random() - .5), pick = (...a) => shuffle(a)[0];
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
        'The view from the helicopter. We do not have a helicopter. Do not ask.')];
      if (!c) return [];
      if (kind === 'onboard') return [pick(`Climb aboard with ${c.owner}.`, `Now we ride with ${c.owner}.`, `Here is the view from the ${c.owner} car.`, `Seat belts on, we are in with ${c.owner}.`, `Room for one more in the ${c.owner} car.`, `Hands and feet inside the lattice, please. This is ${c.owner}.`),
        pick(c.rate > 0 && `${nf(c.rate)} thousand nodes a second on the wheel.`, 'Keep an eye on the boards and the road. They carry the live figures.', `${c.lit} of ${c.lights} ${c.unit || 'VMs'} have finished. That is the row of lights on the wheel.`, report(c))];
      if (kind === 'duel' && other) return [other.rate > 0 && c.rate > other.rate ? pick(`${c.owner} is hunting down ${other.owner}, ${nf(c.rate)} thousand nodes a second against ${nf(other.rate)}.`, `${other.owner} has ${c.owner} in the mirrors, and ${c.owner} has the better node rate.`) : pick(`${c.owner} sits right behind ${other.owner}.`, `${c.owner} and ${other.owner}, close enough to share a node.`, `Nothing between ${c.owner} and ${other.owner} but a few unit steps.`)];
      if (kind === 'chase' || kind === 'heli') return [`${report(c)}${c.camp ? pick(` Campaign ${c.camp}.`, ` That is on ${c.camp}.`, '') : ''}`.trim()];
      return [];
    },
    pass: (a, b) => pick(`${a.owner} goes past ${b.owner}! ${nf(a.rate)} thousand nodes a second will do that.`, `And ${b.owner} has to let ${a.owner} through.`, `${a.owner} takes the place from ${b.owner} on pure node rate.`, `${b.owner} looks left, and ${a.owner} is already on the right.`, `Clean move from ${a.owner}. No crossing changes.`, `${a.owner} was behind ${b.owner}. Was.`, `Goodbye ${b.owner}, says ${a.owner}, politely, at speed.`),
    stunt: (kind, c) => pick(...STUNT[kind](c?.owner)),
    spotted: id => (SPOTTED[id] ? pick(...SPOTTED[id]) : null),
    /** Something to say when nothing happens: a figure, a quip or an exchange. */
    chat() {
      const figures = [
        quick && `${quick.owner} is the quickest today, ${nf(quick.rate)} thousand nodes a second.`,
        slow && slow.owner !== quick.owner && `${slow.owner} takes the scenic route at ${nf(slow.rate)} thousand nodes a second. Every node counts the same.`,
        close && `${close.owner} is almost home, ${(Math.floor(close.share * 1000) / 10).toFixed(1)} percent of the slice reported.`,
        f.nodes > 0 && `${bigWords(f.nodes)} search nodes so far. Somebody has to count them.`,
        f.nodes > 0 && [`${bigWords(f.nodes)} nodes.`, 'I lost count at seven.'],
        f.vms > 0 && `${nf(f.vms)} virtual machines are pushing these cars along, all of them GitHub's.`,
        f.perDay > 0 && `${nf(f.perDay)} ${unit} went into the ledger in the last day.`,
        f.eta > 0 && `At this pace ${f.activeCamp} has ${span(f.eta)} left to run.`,
        f.eta > 0 && ['Are we nearly there?', `${span(f.eta).replace(/^./, x => x.toUpperCase())}, at this pace. Stop asking.`],
        f.total > f.verified && f.verified > 0 && `${nf(f.total - f.verified)} ${unit} still stand between ${f.camp} and the flag.`,
        done.length > 1 && `${done.length} campaigns are in the bag, up to ${done[done.length - 1].id}.`,
        next && `${next.id} is next out of the pit lane.`,
        f.targets && `${f.targets} knots are under test at ${f.steps} steps. If no path ties one, that knot needs more steps.`,
        f.forks > 0 && f.cars.length > f.forks && `${pl(f.forks, 'fork')}, ${f.cars.length} cars. Some of these volunteers have a garage.`,
        f.paused && 'Race control has paused the hand-out for now.',
        ...f.radio.map(r => `From race control: ${r}`),
      ].filter(Boolean);
      const r = Math.random(); return shuffle(r < .42 ? figures : r < .72 ? QUIPS : BANTER).concat(shuffle([...figures, ...QUIPS, ...BANTER]));
    },
  };
}
