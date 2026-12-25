---
name: PanDMONium live
colors:
  sky: "#a5d5ee"
  mist: "#e4f2fa"
  papaya: "#ff7a21"
  navy: "#0e1a3c"
  white: "#ffffff"
  soft: "#3b496d"
  on-navy: "#c3d3ea"
  line: "#c6d9e6"
  red: "#b3121f"
  open: "#24366b"
  yellow: "#ffd21f"
  lift: "#2a3d77"
  faint: "#5d6987"
typography:
  family: Mona Sans (variable, 200-900, width 75-125%)
---

# Design

A race weekend in daylight. The search is a circuit, a run is a car, a campaign is a round of the season.

## Colour
Fields own whole regions: papaya for the bar and Join; in HD the circuit lies in a land of fields and water that follows the weather, in SD powder blue from afar and green up close;
white for the driver list; navy for the subtitles, the camera buttons and the footer. Text is navy, or `soft` on white.
On papaya, text is navy. Red means failed, refused or disputed.
The commentators speak in white and in yellow. Each fork has one livery (`COLORS` in `js/telemetry.js`), different from
every other fork while colours last, and never papaya, navy, white or powder blue. A name always goes with it.

## Type
One family. Headings, names and large figures are extra wide (112-125%) and heavy (700-900) with tight tracking; text is
normal width at 400-450. Sizes are in rem, none below 0.8125rem. No condensed faces and no tabular figures (their zero is slashed).

## Shape and space
Square corners, except the steering wheel and the tyres. No shadows, no cards, no glass. Heavy 2 px navy rules in the
driver list. The 3D scene has flat faces, no textures except words, and soft navy shadows under the bridges. Buttons are solid, at least 44 px high.

## Motion
The page is a broadcast and always moving. One camera flies from the whole circuit into a
cockpit without a cut; scenery grows out of the ground as it comes down. Cars brake for corners and move aside to pass.
New reports flash white. Live figures belong to the world (boards, gantries, road, sky), never stuck on the glass. The
visitor cannot drag the picture. What is solid collides: things fly, tumble, come apart
and mend. From above the road is lit even at night, because its paint is the news. With reduced motion there are no laps, no stunts and no automatic shots.

## Humour
The world is never the same twice: toys, signs, weather and cutscenes rotate, and nothing repeats before everything had its turn.
Jokes come from knots, lattices, proofs and GitHub, and are never needed to understand the page. Nothing asks for a quick
click: the commentators point things out. A joke never states a false figure.

## Truth
Paint and percentages are measured; laps are a show, and both the page and the commentators say so. A run reports how many
tasks it did, not which. Boards and subtitles state only what `/status` and the ledger contain.
