// Everything the two commentators have learned by heart. Al opens (white), Polly answers (yellow); together they are a
// polynomial. A line is a string; an exchange is an array that they say in turn, Al first. No figure about the search
// belongs here: those come from talk.js, which reads the controller and the ledger. Lines stay under 135 characters.
//
// To change the jokes, edit the text between the quotes, or add lines; keep the quotes and the commas. ${n.star} (or ${n},
// ${a}, ${b}) becomes a driver's name; a text that contains one stands between `backticks`. "Name: [ ['Al', 'Polly', 'Al'] ]" is
// one exchange; several in a list take turns. The length of a cutscene follows its lines. Check: node --test web/tests/track.test.mjs

/** What they say when the car goes past something, by toy or sign. */
export const SPOTTED = {
  unknot: ['Unknot parking only. The unknot is a plain loop, so it fits in any space.', ['Is that space taken?', 'Reserved for the unknot. It never turns up tangled.']],
  moves: ['Three warning signs: twist, poke and slide. Those are the Reidemeister moves. They change the drawing, never the knot.', ['Twist, poke, slide. Is that a dance?', 'It is Reidemeister. So, for some people, yes.']],
  midwalk: ['Mind the midwalk! The DMON in PanDMONium is the Dynamic Midwalk Obligation Neutralizer.', ['Midwalk crossing ahead.', 'Obligations will be neutralised. Dynamically.']],
  lean: ['Lean corner. In Lean, "sorry" marks a gap in a proof, so nobody apologises here.', ['The sign at Lean corner is crooked.', 'It is leaning. Please keep up.']],
  limit: ['Limit 24. You need at least 24 steps to tie a trefoil on the lattice. 23 gets you a fine and an unknot.', ['Limit 24. Kilometres an hour?', 'Steps. We measure everything in steps here.']],
  balloon: ['There is the balloon, a trefoil in 24 unit steps. So is this circuit, if you follow the bridges.', ['Who tied that balloon?', 'Somebody with exactly 24 steps to spare.']],
  pretzel: ['A flying pretzel! Pretzel knots are a real family. This one is mostly salt.', ['Did a pretzel just go by?', 'Mathematically, yes. Nutritionally, also yes.']],
  stand: ['A full grandstand today, and there goes the wave.', ['The crowd is doing the wave.', 'Amplitude looks good. Phase could be better.'], 'Listen to that crowd. Or do not, there is no sound.', ['Do they ever go home?', 'They are load-bearing.']],
  snail: ['By the road: brute force. It will get there. It checks everything.', ['Has the snail moved since last lap?', 'It is being exhaustive.'], 'The snail is called Brute Force, and it has never missed a case.'],
  duck: ['A very large rubber duck. Explain your bug to it and drive on.', ['That duck is enormous.', 'So are the bugs, some weeks.'], 'The duck has heard about your code. The duck is disappointed.', ['Does the duck ever answer?', 'It lets you hear yourself. That is worse.']],
  mug: ['A coffee mug and a doughnut. To a topologist, two of the same.', ['Which one is the mug?', 'Wrong question in this company.'], 'Somebody once dunked the mug in the doughnut. Nobody could prove otherwise.'],
  mobius: ['A Mobius strip, one side only. The painter was paid half.', ['Which side of the Mobius strip are we on?', 'The side.']],
  cows: ['Cows by the road. Contented, connected, orientable.', ['Are the cows part of the search?', 'They declined the App. They did take the free grass.'], 'Assume a spherical cow. Those are not. Physics can wait.'],
  gantrycow: ['There is a cow on the gantry.', ['There is a cow on the gantry.', 'There is always a cow on the gantry.'], 'How did it get up there? We have a proof that it exists, but it is not constructive.', ['Has anyone asked the cow?', 'It says it was like this when it got here.']],
  gordian: ['The Gordian knot, sword included. The sign says do not cut. Read the sign, Alexander.', ['Somebody left a sword in that knot.', 'That is one way to change the crossing number.']],
  ufo: ['Do not adjust your set. That cow is being abducted.', ['They are taking the cow again.', 'They put it back every time. Nobody knows why.'], 'Unidentified flying object. Identified cow.'],
  nessie: ['Something in that lake. The sign says: not a knot. With both ends free, the sign is right.', ['Is that Nessie?', 'Two loops and a head. I would call it an open curve.']],
  works: ["Roadworks. Somebody found last year's Christmas lights.", ['What are they digging up?', 'A cable. It went in straight. They never come out straight.']],
  penguins: ['Penguins on the verge, in single file and in good order. A total order, in fact.', ['Penguins?', 'Linux users. Every runner here has one.'], 'Nine penguins marching. No collisions so far. A well-behaved queue.'],
  dish: ['The big dish is listening for GitHub webhooks.', ['What does the dish pick up?', 'Signed attestations, and a little jazz.']],
  totem: ['A stack of lattice cubes, wobbling. Somebody skipped the base case.', ['Will that tower fall?', 'Not by induction.']],
  fans: ['The fans have brought signs. Some of them are even true.', ['Can you read that sign?', 'I can. I wish I had not.'], 'Best-informed fans in motor sport. Worst puns.'],
  yarncat: ['A cat with a ball of yarn. That is our main competitor.', ['Is the cat tying a knot?', 'The cat is increasing the crossing number for sport.']],
  giraffe: ['That giraffe has a trefoil in its neck. It says it is fine. It says it slowly.', ['How did that happen?', 'It looked left, then under, then over.']],
  moai: ['Three stone heads. They have watched every lap. Not one compliment.', ['Do they ever smile?', 'In 1722. Briefly.']],
  octopus: ['An octopus in running shoes. The laces are an open problem.', ['Eight shoes?', 'And one knot. Somewhere.']],
  spaghetti: ['A bowl of spaghetti marked legacy code. Do not pull on anything.', ['Who maintains that?', 'He left in 2011. There is a comment that says sorry.']],
  windmill: ['A windmill, going round. The only one here that admits it is not getting anywhere.', ['Lovely windmill.', 'Constant winding number. I respect that.']],
  knight: ['A chess knight. Silent K. Loud opinions.', ['Knight or knot?', 'It moves in unit steps, two and one. It is practically family.']],
  henge: ['An old stone circle. Reviewers have been looking at it for five thousand years.', ['What is it a proof of?', 'That deadlines are not new.']],
  trex: ['A tyrannosaur. Magnificent. Never once tied its own shoes.', ['It is waving at us!', 'It is trying to reach a lace.']],
  hottub: ['Three cows in a hot tub. No further questions.', ['Is that hygienic?', 'It is Hausdorff. Every cow has her own neighbourhood.']],
  seesaw: ['Two penguins, one cow, one see-saw. The lemma is out of balance.', ['Who is winning?', 'Gravity. On points.']],
  campfire: ['Penguins around a fire, telling stories about segmentation faults.', ['Are penguins allowed marshmallows?', 'One each. It is a well-founded recursion.']],
  flamingos: ['Flamingos. One leg each. That is an assumption, not a proof.', ['Why the one leg?', 'If they lift the other one, the argument collapses.']],
  pirates: ['Pirates! At last, some people who respect rope.', ['What are pirates doing in a pond?', 'Shallow copy.']],
  snowman: ['A snowman with a traffic cone for a hat. Somebody is missing a cone.', ['He looks calm.', 'He has not seen the forecast.']],
  portals: ['Two portals and one penguin, forever. Nobody told it about loops.', ['Could we use the portals?', 'The stewards called that a change of topology.']],
  lighthouse: ['A lighthouse. The sea is four hundred kilometres away. It is being careful.', ['What does it warn against?', 'Off-by-one errors, mostly.']],
  gnomes: ['The gnomes again. There were three of them last lap.', ['Do gnomes count as spectators?', 'They are counting us.']],
  piano: ['A duck at a grand piano. It plays by ear, and it has no ears.', ['What is it playing?', 'A round. It goes over, then under, then over.']],
  juggler: ['Someone is juggling four rings. If two of them link, we have to publish.', ['Are those rings linked?', 'Not yet. Keep the camera on them.']],
};

/** Cutscenes: SCENES[act](names) gives one or more versions of the dialogue. n = { star, rival, rate, share, report, lights }. */
export const SCENES = {
  penguins: n => [
    ['Everybody stop! Penguins!', 'On the racing line. In single file. With luggage.', 'Where are they going?', 'Across. Then I imagine back. It is a reversible process.', `${n.star} is waiting very politely.`, 'There is always one at the end.', 'Take your time, little one. We only have a proof to finish.', 'And we are racing again! Mind the suitcase.'],
    ['Red light! We have pedestrians, and they are formally dressed.', 'That is a commuting diagram, Al.', 'Do penguins have right of way?', 'They have a kernel. That is close.', 'The last one has stopped to look at the crowd.', 'It is waving. It has no idea.', 'Off you go. Clear on the left, clear on the right.', 'Clear on the lattice. Go, go, go!'],
  ],
  abduction: n => [
    [`Hold on. What is that above ${n.star}?`, 'Do not look up. They can tell when you look up.', 'It is taking the car!', 'Only the car? Last week they took a cow and a printer.', `${n.star} is still computing in there. Look at that.`, 'No contact with the ground and the node rate holds. Professional.', 'They are putting it back!', 'With a full tank and a small stamp on the bonnet. How polite.'],
    ['Unidentified object over the circuit.', 'I can identify it. It is a saucer. The cup is still missing.', `${n.star} is leaving the lattice!`, 'Technically that is a third dimension. We allow three.', 'Should we call someone?', 'They have already called us. It was a survey.', 'And down again, gently.', 'Zero crossings changed. The stewards are satisfied.'],
  ],
  duckroll: n => [
    [`${n.star}, do not look in the mirror.`, 'Oh no. The duck is loose.', 'It is rolling! It is actually rolling!', 'You ignored it for nine weeks and never fixed the bug. This is how it ends.', 'It is catching up!', 'Tell it what the function is supposed to do! Say it out loud!', `${n.star} is explaining the code. It is working!`, 'The duck is slowing down. It just wanted to be heard.'],
    ['Something yellow and round is following us.', 'Please say it is the sun.', 'It has a beak.', 'Then it is the review.', `Faster, ${n.star}!`, 'You cannot outrun a rubber duck. You can only be honest with it.', 'It has bounced. It is losing interest.', 'We were lucky. The big one is still in the pond.'],
  ],
  cowdrop: () => [
    ['What did the forecast say today?', 'Cubic, light winds, scattered cows.', 'Scattered what?', 'Look up, Al.', 'They have parachutes! Who trained them?', 'Nobody. That is what makes it impressive.', 'One landed on the racing line.', 'Independent and identically distributed. A textbook sample.', 'Moo.', 'Thank you, Al.'],
    ['Cows at twelve o clock high!', 'Airborne division. The bovine one.', 'Is this about the gantry?', 'It explains the gantry.', 'Every one of them on her feet.', 'They always land in a stable state.', 'I will not laugh at that.', 'You just did. The microphone heard it.'],
  ],
  pitstop: n => [
    [`${n.star} is coming in! Pit stop!`, 'Crew is ready. Six penguins, one jack, no thumbs.', 'What are they changing?', 'The tyres, the oil, and one variable name.', 'Two seconds. Three. Four.', 'They are holding a vote on tabs or spaces.', 'Is it done?', 'Done! They found one part left over. They always do.', `Go, ${n.star}, go!`, 'That was a seal, by the way. The leftover part. Not the animal.'],
    [`Pit lane! ${n.star} needs service.`, 'The penguins are on it. Most of them on the wrong side of it.', 'What is that one doing?', 'Moral support.', `Meanwhile the run reports ${n.report}.`, 'The computing never stops. Only the car does.', 'Jack down!', 'And away! Beautiful work. Nobody was in charge.'],
  ],
  rocketsnail: n => [
    ['What is that noise?', 'I hear nothing. It is a silent page. But I do see a rocket.', 'It is the snail! Brute Force has rockets!', 'It finally asked for more hardware.', `It is right behind ${n.star}!`, 'Same algorithm. Bigger invoice.', 'There it goes!', 'Still checking every case. Just louder.', 'Will it stop at the finish?', 'It has never needed to know how.'],
    ['Polly, the snail is not in its place.', 'Then where, oh. Oh, that is new.', 'Two boosters and a helmet.', 'Exponential growth. Somebody read the chapter upside down.', `${n.star} has been overtaken by a mollusc!`, 'I have waited years to say that sentence. You took it from me.', 'It waved.', 'With an eye. They do that.'],
  ],
  serpent: () => [
    ['Something large is crossing the circuit.', 'Over the road, under the ground, over the road again.', 'Is it a sea serpent?', 'It is an alternating diagram, with teeth.', 'Everybody has stopped to watch.', 'I would also stop. Stopping is excellent here.', 'How many crossings is that?', 'Three. It is showing us the trefoil. It has read the paper!', 'And it is gone.', 'Peer review from the deep. It had no comments.'],
    ['Nessie has left the lake!', 'That is not a lake animal. Look at that span.', 'Does it count as an obstacle?', 'It counts as a closed curve if it ever bites its tail.', 'It is going round again!', 'Do not bite, do not bite, do not bite.', 'It did not bite.', 'An open question, then. Drive on.'],
  ],
  colossus: () => [
    ['Did you feel that?', 'My tea felt that.', 'There is a penguin. It is as tall as a cathedral.', 'Ah. The maintainer.', 'Should somebody say something?', 'Be polite. Attach a minimal example.', 'It walked right through the bridge!', 'That is what we call a breaking change.', 'It is not even looking at us.', 'It will get back to us in six to eight weeks.'],
    ['Big foot. Very big foot.', 'Everybody stay calm and backwards compatible.', 'What does it want?', 'It wants us to use the newest version. They all do.', 'The cars are driving between its feet!', 'A lower bound on the penguin has been established.', 'It is taking the bridge with it!', 'Do not worry. The bridge is under version control.', 'And off it goes, over the hills.', 'Good night, sweet kernel.'],
  ],
  doughnut: n => [
    ['Falling object! Falling object!', 'Round, pink, glazed. It is a doughnut, Al.', 'It is standing on the track!', 'Genus one. There is exactly one way through.', `${n.star} is going for the hole!`, 'Through the hole! That is a longitude and a snack.', 'Everybody through!', 'Now we are all linked with a doughnut. Legally, too.', 'Who is going to clean this up?', 'I brought a mug. It is the same thing.'],
    ['Polly, the sky is making pastry.', 'That one has sprinkles of doubt on it.', 'It bounced!', 'Good crumb structure. Look at that recovery.', `Thread the needle, ${n.star}!`, 'Over, under, and through the middle. Now THAT is knot theory.', 'I am hungry.', 'You are always hungry. Where is your sandwich?', 'We do not talk about the sandwich.'],
  ],
  launch: () => [
    ['There is a rocket on the infield.', 'It has been there all season. You said it was a lamp.', 'It is counting down!', 'Twenty-four steps to orbit. Not twenty-three.', 'Five. Four. Three.', 'You forgot the base case.', 'Zero!', 'We have lift-off! Up, up, up, up, up!', 'What is on board?', 'A cow. She volunteered.', 'Did she?', 'She signed something.'],
    ['Smoke on the infield!', 'Controlled smoke. The best kind.', 'Is this part of the search?', 'We ran out of lattice. They have gone to get more.', 'Three. Two. One.', 'And there goes the budget.', 'Look at it climb!', 'Straight up. One direction only. A very honest path.', 'Will it come back?', 'It has to. The path must close.'],
  ],
  frozen: n => [
    ['What happened? Everything has stopped.', 'We paid for one very expensive millisecond. Enjoy it.', `${n.star} is hanging in the air!`, 'Look at the wheels. Look at the ducks. Why are there ducks?', 'There are always ducks. You just never see them at full speed.', 'That is the most worrying thing you have ever said.', 'Can we stay here?', 'Time is a resource. We are on the free plan.', 'Here it comes back.', 'Breathe in.'],
    ['Freeze!', 'Thank you. I wanted to look at this one properly.', 'Beautiful line through the air.', `${n.star}, four wheels, zero contact, no regrets.`, 'So this is what the snail sees all day.', 'Now you understand the snail.', 'I feel I should apologise to it.', 'It will hear you by Thursday.'],
  ],
  photo: n => [
    [`${n.star} and ${n.rival}, side by side!`, 'Slow it down. Slower. I want to see the pixels sweat.', 'Who is ahead?', `By half a unit step, ${n.rival}. The lattice does not have half unit steps.`, 'So it is a tie?', 'We say knot.', 'I walked into that.', 'You did. At one fifth of the speed.'],
    ['Look at this! Nothing between them!', `Say it slowly, Al. ${n.star}.`, 'And.', `${n.rival}.`, 'My heart is beating once per sentence.', 'Mine too. Shall we do the slow voice?', 'Nooooo.', 'Yessssss.'],
  ],
  wedding: () => [
    ['We interrupt this race for an announcement.', 'Two penguins are getting married on the infield.', 'They are tying the knot!', 'I have waited all season for you to say that.', 'The cow is asking if anyone objects.', 'The duck is looking at someone. It is only looking.', 'They said yes!', 'In sickness and in health, in range and in work-unit mode.', 'I am not crying.', 'It is a silent page, Al. Nobody can prove it.'],
    ['Is that a wedding?', 'A small ceremony. Forty minutes of small talk about ice.', 'How did they meet?', 'In a queue. First in, first out.', 'The arch has a trefoil on it. Lovely detail.', 'Twenty-four steps to the altar. They counted.', 'You may now link.', 'Linking number one! Congratulations!', 'Back to the race.', 'I want cake. Is there cake? It should be a torus.'],
  ],
  streaker: () => [
    ['There is something on the track!', 'It is the unknot! And it has nothing on!', 'No crossings! Not a single crossing!', 'Cover the children. Cover the topologists.', 'The stewards are after it.', 'You cannot catch the unknot. There is nothing to hold on to.', 'One steward is down!', 'It rolled away. It is the only thing it knows.', 'Shameless.', 'Trivial, Al. The word is trivial.'],
    ['Pitch invasion!', 'One plain loop, running free. Good form, actually.', 'How do they do it without tangling?', 'By never having been anywhere.', 'Five penguins in pursuit.', 'Four and a half. That one is having a lie-down.', 'And it is over the barrier!', 'The crowd loves it. Everybody dreams of being that simple.'],
  ],
  safetysnail: n => [
    ['Safety car! We have the safety car!', 'Al. That is the snail.', 'It has a light on.', 'It has authority. Nobody overtakes authority.', `${n.star} is right behind it, in first gear.`, 'In no gear. That car is leaning on a hill.', 'How long will this take?', 'It is checking the track. All of it. Every stone.', 'It found a stone!', 'It is going round the stone. Now it is going round it again, to be sure.', 'And we are green!', 'Exhaustive. In both senses.'],
    ['Yellow flags. Everybody slow down.', 'Slower than that. The snail has a schedule.', 'I admire its confidence.', 'It has never been wrong. It has also never been on time.', 'The queue goes back to the bridge!', 'First in, first bored.', 'The light is off! Go!', 'Thank you, Brute Force. We feel very safe and slightly older.'],
  ],
  cowdriver: n => [
    ['There is a car I do not know next to us.', 'Number zero. Late entry.', 'Polly, a cow is driving it.', 'And using the mirrors. That is better than most.', `It is level with ${n.star}!`, 'Good hands. Hooves. Good hooves.', 'Does it have a licence?', 'It has an open source licence. It ate the paper.', 'There it goes!', 'Milk run.'],
    ['Who let the cow have a car?', 'Nobody let her. She filed a pull request.', 'And somebody merged it?', 'All the checks were green. She likes green.', `${n.star} is letting her through.`, 'You would too. She does not brake for theorems.', 'What a talent.', 'Outstanding in her field.', 'No. No, Polly.', 'I am not sorry. We are not allowed to be sorry here.'],
  ],
  interview: n => [
    [`We have ${n.star} on the line. How is it going out there?`, `The dashboard says ${n.report}.`, 'And the pace?', `${n.rate} thousand nodes a second. That is not bragging, that is telemetry.`, 'Any message for the fans?', 'It is flashing one light. That is either hello or a checkpoint.', 'What do you say to people who call this a pointless exercise?', 'It has closed the window.', 'Great talk.', 'Our reporter has been a penguin. Good night.'],
    [`Live from the track, ${n.star}! What is going through your head?`, 'Lattice paths. By the look of it, all of them.', 'Do you ever get tired?', 'It is a virtual machine, Al. It gets restarted.', `I see ${n.lights} on the wheel.`, 'That is how far they are. They do not do small talk.', 'One last question. Who took my sandwich?', 'No comment. Interesting. It said no comment.'],
  ],
  disco: n => [
    ['Who turned the lights off?', 'Who turned the lights ON?', 'Is that a disco ball?', 'It is a sphere. Genus zero, funk one hundred.', `${n.star} is dancing!`, 'Look at those hips. Those are axles, but still.', 'The cow has the best moves.', 'She was in a video once.', 'Do the twist!', 'Reidemeister one! Do the poke! Reidemeister two!', 'I am too old for the slide.', 'Nobody is too old for the slide, Al.'],
    ['Did you order a disco?', 'I ordered a disk. There may have been an O.', 'Everybody is on the floor!', 'The floor is a ledger. Please dance on the verified parts.', 'The penguins do not miss a beat.', 'They are synchronous. We tried async once. Terrible party.', 'One more song!', 'It is a loop. It is always one more song.'],
  ],
  troll: n => [
    ['Trouble ahead. There is a troll on the road.', 'It has a club and a clipboard.', 'It wants a toll.', 'One lemma per car. That is the going rate.', `What is ${n.star} offering?`, 'A lemma about triangles. The troll is reading it.', 'It is nodding!', 'It found a typo. It is so happy.', 'We are through!', 'Never insult a troll, Al. They review for the good journals.'],
    ['Who goes there, it says.', 'A closed path of unit steps, tell it. Quickly.', 'It does not believe us.', 'Show it the Lean file.', 'It is checking the axioms!', 'That is not a troll. That is a referee.', 'Accepted!', 'With minor revisions. Drive before it changes its mind.'],
  ],
  trebuchet: () => [
    ['What are the penguins building?', 'A trebuchet. It throws ninety kilos over three hundred metres.', 'What does it throw?', 'You are not going to like this.', 'THAT WAS A COW.', 'She wanted to see the bridges from above.', 'There goes another one!', 'A perfect parabola. Quadratic, with bells on.', 'Is this how the cow got on the gantry?', 'Case closed. Constructive proof at last.', 'Again!', 'You have to stop encouraging them.'],
    ['Look at the infield!', 'Medieval engineering. Modern dairy.', 'Fire!', 'You say loose. Nothing is on fire. Yet.', 'She is waving on the way up!', 'And taking notes. She does this for science.', 'Where do they land?', 'The rocket people had a mattress left over.', 'All of this is on the free plan?', 'Public repository, Al. Minutes are free. Cows are extra.'],
  ],
  laser: n => [
    [`There is a red dot in front of ${n.star}.`, 'And a very large cat behind it.', 'Who is holding the laser?', 'I am not holding a laser.', 'Polly.', 'I am holding a small pointer for my slides.', 'It is going to pounce!', 'Look at that wiggle. That is pure mathematics.', 'It missed!', 'It never wants to catch it. It is a researcher.'],
    ['Big cat! Big cat on the track!', 'Stay still. Cats see derivatives.', `It wants ${n.star}!`, 'It wants the dot. They both do. It is a love triangle.', 'Turn the laser off!', 'I cannot. I am enjoying myself.', 'POUNCE!', 'And now it is washing, as if nothing had happened. Iconic.'],
  ],
  giant: n => [
    [`Is it me, or is ${n.star} getting bigger?`, 'It is not you. You are getting smaller.', 'It is as big as a house!', 'Knots do not care about size. Same shape, same knot.', 'What about parking?', 'Parking cares about size. Parking cares deeply.', 'The others look like toys.', 'Zoom out far enough and everybody is a point, Al.', 'That is oddly comforting.', 'It should not be. Here it comes down again.'],
    [`${n.star} pressed the wrong key.`, 'Ctrl and plus. Several times.', 'Can it still take the corner?', 'It IS the corner.', 'Will the bridge hold?', 'The bridge was proved. Not tested. Proved.', 'It is shrinking!', 'Ctrl and zero. We have all been there.'],
  ],
  conga: () => [
    ['There is a conga line on the track.', 'It has no first dancer and no last dancer. Look closely.', 'They are going in an eight!', 'A closed curve with one crossing. It could still be undone.', 'By whom?', 'By the duck. The duck is not holding on properly.', 'Should we join in?', 'Never cut a conga line, Al. That changes the invariant.', 'And off they go, into the trees.', 'They will come round again. They have to.'],
    ['Party on the straight!', 'Penguin, penguin, cow, penguin, duck. That is a sequence.', 'What comes next?', 'Penguin, then cat. I have written it down.', 'You are very fun at parties.', 'I am standing next to one. That is close enough.', 'They are making way!', 'Thank you, thank you. Lovely rhythm. Prime, even.'],
  ],
  wrongway: n => [
    ['Traffic report! Cows on the circuit, going the wrong way!', 'Three of them. At a gallop.', `${n.star}, watch out!`, 'Orientation reversed. On this knot, nobody can tell the difference.', 'I can tell the difference!', 'The trefoil is reversible, Al. It is in all the books.', 'They went past!', 'Very close. I saw eyelashes.', 'Where are they going?', 'Yesterday, I think.'],
    ['Something is coming towards us.', 'That is the cavalry. It is mostly Friesian.', 'They are in our lane!', 'We are in theirs. They registered it.', `Hold your nerve, ${n.star}!`, 'And, breathe.', 'What was that about?', 'Free grass at the start line. News travels.'],
  ],
};

/** When two cars are close: [chaser, leader] => exchange. */
export const DUELS = [
  (a, b) => [`${a} is all over the back of ${b}!`, 'Close enough to read the licence. It is MIT.', 'Will there be a pass?', 'There will be a pass, a merge, or a very awkward conversation.'],
  (a, b) => [`${b} can hear ${a} breathing.`, 'They are virtual machines. That is a fan.', 'It is still intimidating.', 'It is a very big fan.'],
  (a, b) => [`Here we go. ${a} against ${b}.`, 'I have popcorn.', 'Is that my popcorn?', 'It is our popcorn. Since about a minute ago.'],
  (a, b) => [`${a} looks left. ${a} looks right.`, `${b} looks straight ahead and pretends not to notice.`, 'Classic.', 'I do the same at family dinners.'],
  (a, b) => [`Nothing between ${a} and ${b}.`, 'Only a polite silence and four tyres.', 'Somebody has to give way!', 'Nobody has to. That is what makes it television.'],
  (a, b) => [`${a} would like to pass, please.`, `${b} is thinking about it.`, 'How long can you think about it?', 'We have a timeout for that. It is eight hours.'],
  (a, b) => [`What do you think ${a} is saying to ${b}?`, 'Something with a lot of vowels.', 'And the answer?', 'A checkpoint. Cold as ice.'],
  (a, b) => [`${a} and ${b}, wheel to wheel to wheel to wheel.`, 'That is four wheels. There should be eight.', 'I got excited.', 'Off by four. It happens to the best of us.'],
];

/** Something about the weather when it turns. */
export const WEATHER = {
  day: [['And the sun is back.', 'Somebody turned it off and on again.'], 'Clear skies again. You can see all three crossings.'],
  golden: [['Look at that light. Golden hour.', 'Golden ratio, Al. About one point six hours.'], 'The sun is going down over the trefoil. It will have to go under, then over.'],
  night: [['It is dark. When did it get dark?', 'Around the corner. We came out on the other side of the knot.'], ['Stars! Look at all those stars.', 'Four thousand three hundred and, no. I blinked. Start again.'], 'Night race! Headlights on, theorems off.'],
  snow: [['It is snowing!', 'Six-fold symmetry on every flake. Show-offs.'], 'Snow on the circuit. The snowman was right all along.'],
  rain: [['Rain. Did you bring an umbrella?', 'I brought a cover. An open one.'], 'Rain at last. The ducks have been very patient.'],
  mist: [['I cannot see a thing.', 'Then we proceed by pure reason.'], 'Fog on the circuit. The search space has never looked more like itself.'],
  moon: [['Polly, where is the grass?', 'We have gone up in the world. Gravity is optional now.'], 'Low gravity on the circuit. Every bump is a career choice.'],
  candy: [['Why is everything pink?', 'Somebody let the doughnut choose the colours.'], 'The world has gone sweet. Do not lick the bridge.'],
};

const STUNT = {
  spin: n => [`${n} spins right round! A full turn, and the knot type is unchanged.`, `A pirouette from ${n}. Completely unnecessary. Beautiful.`, `${n} goes round once and carries on. That is a Reidemeister one, if I ever saw it.`],
  wheelie: n => [`${n} pulls a wheelie! Two wheels fewer, same node rate.`, `Nose up for ${n}. The stewards are looking the other way.`, `${n} is showing us the underside. Very well verified, that underside.`],
  hop: n => [`${n} takes off! For a moment there, no contact with the lattice.`, `Air under ${n}! And back down on the integers.`, `A hop from ${n}. One unit step, straight up.`],
  barrel: n => [`A barrel roll from ${n}! Framed, writhing, magnificent.`, `${n} goes over sideways and lands on its feet. Wheels. Lands on its wheels.`],
  backflip: n => [`BACKFLIP! ${n} has done a backflip! Did the slice even notice?`, `${n} goes heels over head. The judges give it a prime.`],
  reverse: n => [`${n} is driving backwards. The proof still works. It always does.`, `${n} is checking the last corner again. From this side.`],
  inflate: n => [`${n} is swelling! Did somebody forget to free the memory?`, `Look at the size of ${n}! And there it goes, garbage collected.`],
  shrink: n => [`Where is ${n}? There! Tiny! Adorable!`, `${n} has been compressed. Lossless, we hope.`],
  twowheels: n => [`${n} on two wheels! The other two are on standby.`, `${n} at an angle. An acute one. A cute one, too.`],
  shimmy: n => [`${n} has the wiggles. Nobody knows why. Nobody minds.`, `Shake it, ${n}! That is pure writhe.`],
  cubes: () => ['It is raining lattice cubes!', 'Cube shower over the circuit. Unit volume, light winds.', 'Somebody has dropped the lattice.'],
};
export const stunt = (kind, n) => STUNT[kind](n);

/** Things on the road. ahead: when they come in sight; hit: when a car goes through them. n = the car's owner, m = the other's. */
export const SMASH = {
  crates: { ahead: [n => `Somebody has stacked boxes on the racing line. ${n}!`, () => 'Delivery! Who ordered ten crates, to the middle of the road?'], hit: [n => [`${n} has opened all of them at once!`, 'Unboxing video, two seconds long.'], () => ['And the stack is gone.', 'Stack overflow. Classic.']] },
  glass: { ahead: [() => 'Two penguins are carrying a very large window. No. No, no, no.', () => 'Oh, that is a pane of glass. This has never once ended well.'], hit: [() => ['There goes the window!', 'It is now a very detailed window.'], n => [`${n} went straight through the glass!`, 'They were so close to the other side. They always are.']] },
  fruit: { ahead: [n => `A fruit stall! ${n}, mind the fruit stall!`, () => 'There is a cow selling oranges on the racing line. I have questions.'], hit: [() => ['MY ORANGES!', 'Sphere packing, Al. And now sphere unpacking.'], () => ['Fruit everywhere!', 'Compare apples and oranges. Quickly, before they roll away.']] },
  pins: { ahead: [n => `Ten pins ahead. ${n} is lining up.`, () => 'Someone has mistaken the road for a bowling alley.'], hit: [n => [`STRIKE for ${n}!`, 'Ten down, none to go. Proof by exhaustion.'], () => ['All ten!', 'It helps when the ball has an engine.']] },
  penguinpins: { ahead: [() => 'Those are not pins. Those are penguins, standing like pins.', () => 'Ten penguins in a triangle. I do not think they know what this is.'], hit: [() => ['They are flying!', 'Penguins cannot fly, Al. They are being very quickly informed.'], () => ['Strike!', 'They are getting up again. They want another go!']] },
  cones: { ahead: [() => 'Roadworks. Nine cones, no road worker.', n => `Cones ahead. ${n} may go around. ${n} will not go around.`], hit: [() => ['One, two, three, all of them.', 'Conic sections. Lots of sections.'], n => [`${n} has collected the cones.`, 'The lane is open. All of the lanes are open.']] },
  bales: { ahead: [() => 'Hay bales! And a penguin on top, enjoying the view.', () => 'There is a haystack on the track. Nobody mention needles.'], hit: [() => ['Straight through the hay!', 'They found the needle.'], n => [`${n} is now mostly hay.`, 'The cow on the gantry is watching with great interest.']] },
  cake: { ahead: [() => 'A cake. A three-storey cake. In the braking zone.', n => `Is it somebody's birthday? ${n}, do NOT stop for cake.`], hit: [() => ['THE CAKE!', 'It is a layered architecture, Al. It was a layered architecture.'], n => [`${n} had a slice.`, 'A slice of the cake or a slice of the search?', 'Yes.']] },
  cards: { ahead: [() => 'Careful. Someone has spent all day on that house of cards.', () => 'A house of cards on a race track. That is my kind of confidence.'], hit: [() => ['It is down!', 'One missing lemma, and the whole thing goes.'], () => ['There goes the house of cards.', 'It was not checked in Lean.']] },
  piano: { ahead: [() => 'Two penguins are moving a piano. Across a race track.', n => `Piano! ${n}, that is a grand piano!`], hit: [() => ['What key was that?', 'All of them.'], n => [`${n} hit the piano!`, 'B flat. Very flat.']] },
  cars: { hit: [(n, m) => (n === m ? `${n} has bumped into ${n}. They will have to exchange insurance with the mirror.` : [`Contact! ${n} and ${m}!`, 'A merge conflict. A physical one.']), (n, m) => (n === m ? [`${n} against ${n}. Contact!`, 'Self-intersection! That is not allowed!'] : [`${m} has lost a wing!`, `${n} has lost a wing too. They could share.`]), () => ['They touched!', 'No path may visit the same point twice. We are very strict about that.']] },
};

/** Bets on a real overtake: open, won, lost. k = sandwiches Al owes Polly after this one (negative: Polly owes Al). */
export const BETS = {
  open: [(a, b) => [`One sandwich says ${a} gets past ${b}.`, 'Within half a minute? You are on.'], (a, b) => [`I have a feeling about ${a}. ${b} is next.`, 'I will take that bet. Loser brings lunch.'], (a, b) => [`${a} is quicker than ${b}. Sandwich?`, 'Sandwich. The clock is running.']],
  won: [(a, b) => [`THERE! ${a} past ${b}! I told you!`, 'Fine. Cheese or cheese?'], (a, b) => [`${a} did it! Goodbye ${b}, hello lunch!`, 'You had better telemetry. That is cheating with extra steps.']],
  lost: [(a, b) => [`${b} is still ahead. I do not want to talk about it.`, 'Then talk about my sandwich. Extra pickles.'], (a) => [`Come on, ${a}. Too late. That is time.`, 'Never bet against a slow car with nothing to prove.']],
  tally: k => (k === 0 ? 'So we are level. Nobody eats.' : k > 0 ? `That makes ${k} sandwich${k > 1 ? 'es' : ''} you owe me, Al.` : `That makes ${-k} sandwich${k < -1 ? 'es' : ''} I owe you. I am keeping no receipts.`),
};

/** Stories told in instalments, minutes apart. The visitor's place in each one is remembered in the browser. */
export const SAGAS = {
  sandwich: [
    ['Polly, have you seen my sandwich?', 'No. Why, is it missing?', 'It was right here. Next to the ledger.', 'Then it is recorded. Somewhere.'],
    ['About the sandwich.', 'Still?', 'There are crumbs on the gantry.', 'Al, that is grass. The cow is up there.', 'The cow does not eat cheese.', 'Has anyone proved that?'],
    ['I have made a list of suspects. The cow, the duck, the snail.', 'The snail would still be on its way.', 'That is what it wants us to think.'],
    ['I checked the tape. Somebody walks past at two minutes to noon.', 'Who?', 'Short. Black and white. Formal.', 'Al, that is nine suspects.'],
    ['The penguins have an alibi. They were in a queue.', 'All of them?', 'First in, first out. It checks.', 'Then we are looking for someone who jumps queues.'],
    ['Polly. What is that behind your monitor?', 'A napkin.', 'It is MY napkin.', 'It is an open source napkin.'],
    ['You ate my sandwich.', 'I verified your sandwich. Exhaustively. There was nothing left to check.', 'Two years we have worked together.', 'I will buy you a new one.', 'With pickles?', 'With pickles. Case closed.'],
  ],
  intern: [
    ['We have a new intern today.', 'Good. Where is he?', 'I sent him to untie the circuit.', 'Al. That cannot be done.', 'It keeps him busy.'],
    ['Any news from the intern?', 'He says he is nearly there.', 'He cannot be nearly there.', 'He has a very positive attitude.'],
    ['The intern has asked for scissors.', 'NO SCISSORS.', 'That is what I said. He took it personally.'],
    ['The intern called. He pulled one end, and the other end moved.', 'There are no ends.', 'He found that out too. He is a little pale.'],
    ['He has written it all down. Why it cannot be untied. Four pages.', 'Is it right?', 'I gave it to the troll. The troll cried.', 'Then it is right.'],
    ['The intern has been promoted.', 'To what?', 'He is sending the next intern.'],
  ],
  lemma: [
    ['You know the cow on the gantry has a name?', 'I did not.', 'Lemma.', 'Of course it is.'],
    ['I asked around about Lemma. She was not on yesterday\'s gantry.', 'Where was she?', 'On another gantry.', 'So she commutes.'],
    ['I left a ladder at the gantry last night.', 'That is kind. Did she come down?', 'There are two cows up there now.', 'Take the ladder away, Al.'],
    ['Lemma has published something.', 'The cow?', 'On cows and gantries. It is a short paper. It just says: yes.', 'Clear. Elegant. I would have liked one more example.'],
    ['Do you think Lemma is happy up there?', 'She has a view, a bridge and no meetings.', 'I will get the ladder.', 'For her?', 'For me.'],
  ],
  gnomes: [
    ['Polly, how many gnomes were there this morning?', 'Three. Why?', 'No reason.'],
    ['Four gnomes.', 'You miscounted.', 'I counted twice. The second time there were five.'],
    ['I have set up a camera on the gnomes.', 'And?', 'The camera is now facing the other way. It has a little hat on.'],
    ['We received a letter. It is very small.', 'What does it say?', 'It says: nice circuit, we will take the left half.', 'Do not sign anything.'],
    ['I made peace with the gnomes.', 'How?', 'I told them about the two halves of a sphere. They are still looking for the edge.'],
  ],
  weatherman: [
    ['Who does our weather, by the way?', 'I do. I have a dial.', 'You have a WHAT?'],
    ['Can I try the dial?', 'No.', 'Just one turn.', 'Last time you had one turn it rained cubes for a week.'],
    ['Polly is out for a moment. I am touching the dial.', 'I am right here, Al.'],
    ['What does the last setting on the dial do?', 'We do not use the last setting.', 'It has a picture of a doughnut on it.', 'We do not use the last setting.'],
  ],
  rivals: [
    ['Have you heard about the other circuit?', 'Which other circuit?', 'The figure-eight. They have FOUR crossings.', 'More crossings, less soul.'],
    ['The figure-eight people sent us a postcard.', 'What does it say?', 'It looks the same in the mirror. They are very proud of that.', 'Show-offs. We are chiral and we like it.'],
    ['The figure-eight circuit wants a friendly.', 'Home or away?', 'They suggested we join the tracks.', 'A connected sum? On a first date?'],
    ['I told the figure-eight people no.', 'How did they take it?', 'They turned around twice and left the way they came.', 'Typical.'],
  ],
};

export const BANTER = [
  ['I am Al.', 'And I am Polly. Together we are a polynomial.'],
  ['How many steps does a trefoil need?', '24. Same answer as last lap.'], ['Could it be 23?', 'It could not. Somebody checked. That is the whole job.'],
  ['What happens if we find a shorter one?', 'Then it was a very good day and a long paper.'], ['What do the drivers eat?', 'Closed paths. By the billion.'], ['Who is steering?', 'A depth-first search.'], ['Is this racing or mathematics?', 'Yes.'],
  ['I had a rope trick to show you.', 'Is it a knot?', 'I am afraid not.'], ['Why do the roads cross?', 'To get to the other side. Then under it, then over it again.'], ['Lovely bridge.', 'Take it away and the whole circuit falls apart into a loop.'],
  ['Do we ever run out of paths?', 'That is the plan.'], ['What is in the trophy cabinet?', 'Lower bounds, mostly.'], ['Any pit stops today?', 'A checkpoint now and then. No tyres, all ledger.'], ['Have you read the rulebook?', 'It is written in Lean. It read me.'],
  ['Which way up is this knot?', 'It does not mind.'], ['Did you tie your shoes this morning?', 'One of them. The other is a conjecture.'], ['What is the fastest way round?', 'There is one way round. That is what makes it a knot.'],
  ['My headphones are in a knot.', 'Then join the ends and send us the length.'], ['Will there be a podium?', 'There will be a commit.'], ['How is the weather?', 'Cubic, with a chance of pretzels.'], ['Did that car just drive under itself?', 'Not yet. Give it half a lap.'],
  ['Do you ever dream about knots?', 'I dream about rope. It is a cry for help.'], ['What is your favourite knot?', 'The unknot. It asks for nothing.', 'That is beautiful.', 'It is also a warning.'], ['Knock knock.', "Who's there?", 'Trefoil.', 'Trefoil who?', 'Exactly. Nobody can tell from one side.'],
  ['What is purple and commutes?', 'An Abelian grape. That joke is older than both of us.'], ['If a car falls off the lattice, does it make a sound?', 'It makes a stack trace.'], ['My doctor says I need more steps.', 'How many?', 'At least 24.'],
  ['I bought a self-tying rope.', 'Does it work?', 'I do not know. It will not let me in.'], ['Is the glass half full?', 'The glass is a disk. The filling is irrelevant.'], ['I wrote a poem.', 'Please do not.', 'Over, under, over, under.', 'All right. That was good.'],
  ['What did you do before this?', 'I counted sheep for a sleep laboratory.', 'And?', 'I never got past four.'], ['Say something nice about my commentary.', 'It terminates.'], ['How long have we been on air?', 'It is a closed curve, Al. There is no start.'],
  ['Do you think the viewers are still there?', 'One of them is. Hello. You should drink some water.'], ['Someone wrote in to ask what the point is.', 'Of the race or in general?', 'They did not say.', 'Then tell them: lower bounds.'],
  ['I tried to teach the duck chess.', 'How did it go?', 'It sat on the board. I resigned.'], ['Which came first, the chicken or the egg?', 'Neither. We found a cow.'], ['What is the opposite of a knot?', 'A mirror image. Or a Monday.'],
  ['My rope came back from the cleaners.', 'And?', 'It is a different rope. Same knot, though.'], ['Can you do the voice?', 'What voice?', 'The dramatic one.', 'IN A WORLD OF UNIT STEPS.', 'Thank you. That will last me all day.'],
  ['Would you rather fight one giant duck or a hundred small ones?', 'I have seen the giant one roll. A hundred, please.'], ['I have a theory.', 'Is it proved?', 'No.', 'Then you have a feeling, Al.'], ['Did you see that?', 'I see everything. It is a very small booth.'],
  ['What is that button?', 'Which one?', 'The big red one.', 'It orders tea. We think.'], ['How do you stay so calm?', 'I have accepted every axiom.'], ['Is it cold in here?', 'You are sitting under the discrete topology. No open windows, no neighbours.'],
  ['My grandmother could knit a trefoil.', 'On purpose?', 'We never asked.'], ['The producer says we should mention the sponsors.', 'We have no sponsors.', 'Then I would like to thank nobody.', 'Beautifully put.'],
  ['Do penguins have knees?', 'They do, Al. Look it up. It will change your day.'], ['Tell me something I do not know.', 'The snail has a middle name.', 'What is it?', 'And.', 'Brute And Force?', 'It is a family name.'],
];

export const QUIPS = [
  'The laps are for show. The paint on the track is the real progress.', 'Every result comes back signed by GitHub. No signature, no points.', 'You could be on this grid. Fork, switch on Actions, install the App.', 'Actions minutes on a public repository are free, so nobody here is paying for fuel.',
  'Lovely weather for an exhaustive search.', 'Follow the road over and under its bridges and you have tied a trefoil. This circuit is a knot.', 'No driver has ever turned the wheel here. It is all lattice paths under the bonnet.', 'Turn left, turn right, go up, go down. On the lattice there is nothing else to do.',
  'If you can untie this circuit without cutting it, please write to us. Then check your work.', 'Nobody retires in this race. They time out.', 'The safety car today is a proof assistant.', 'I have been told not to say that it is getting knotty out there.', 'Three crossings on this circuit. Take away one and you could pull it straight.',
  'A closed path of odd length? Not on this lattice. You always come home in an even number of steps.', 'Some say the stewards read every node. The stewards are a script, so yes.', 'Somewhere out there is a path nobody has looked at. Not for much longer.', 'Overtaking on the bridge is allowed. Overtaking through the bridge is not.',
  'A reminder to spectators: please do not feed the search.', 'Tyres are fine, fuel is fine, crossing number is three.', 'That corner has claimed many a self-avoiding walk.', 'In this sport the winner is whoever finds nothing, thoroughly.', 'We go again. We always go again. It is a closed curve.',
  'The fans want drama. The fans will get lower bounds.', 'If it looks easy, you are looking at the unknot.', 'There is no shortcut on this circuit. That is rather the point of the paper.', 'If you have just joined us: hello. If you have just left us: rude.', 'We would show you a replay, but it would look exactly like the next lap.',
  'A big hello to everybody watching on a second monitor. We will not tell your boss.', 'Remember: a watched slice still computes. We tested it. We watched.', 'The pit lane smells of coffee and determination today. And penguin.', 'Statistically speaking, something with a cow in it is about to happen.',
  'Our legal team would like to say that no ducks were harmed. The duck has declined to say anything.', 'Fun fact: the left-handed trefoil and the right-handed one have never met. It would be awkward.', 'Please keep your arms, legs and tentacles inside the picture.',
  'This circuit was built without a single straight answer.', 'If your car has more than one hole, please see a topologist.', 'That is why we wear helmets. That, and the pretzels.', 'You are watching the only race in the world where everybody hopes that nothing turns up.',
  'I am getting a message in my ear. It is Polly. She is sitting next to me.', 'The commentary box is a cube. Of course it is.', 'Lost property today: one glove, one lemma, and a cow. No, the cow is fine. She is just early.',
];
