// Weather and light. In HD the whole land changes with it, also from far above; in SD the view from far above stays as it is.
// light multiplies every colour; dark turns the lights on; sun lets clouds throw shadows; white is snow on the ground,
// damp puddles, veil banks of fog; fall is what comes down (or up).

export const MOODS = {
  day: { top: '#6fb8e0', haze: '#d6ebf6', grass: '#69b870', light: [1, 1, 1], sun: 1, stars: 0, dark: 0 },
  golden: { top: '#7a86c8', haze: '#ffc48a', grass: '#8bb05e', light: [1.04, .86, .72], sun: .7, stars: 0, dark: .25 },
  night: { top: '#0a1030', haze: '#26356b', grass: '#3f8a63', light: [.44, .5, .78], stars: 1, dark: 1 },
  snow: { top: '#a9bfd2', haze: '#eaf1f7', grass: '#e8f0f6', light: [.95, .98, 1.04], white: 1, stars: 0, dark: 0, fall: { color: [1, 1, 1, .95], size: 1.1, v: [9, 5, -26] } },
  rain: { top: '#5f7690', haze: '#aebdca', grass: '#4f9a66', light: [.74, .8, .9], damp: 1, stars: 0, dark: .5, fall: { color: [.72, .84, .95, .7], size: .55, v: [14, 0, -190], streak: 1 } },
  mist: { top: '#c3d2dc', haze: '#dde6ea', grass: '#7fae88', light: [.93, .96, .97], veil: 1, stars: 0, dark: .35, thick: 5 },
  moon: { top: '#05070f', haze: '#1c2236', grass: '#a9adb8', light: [.92, .94, 1.02], stars: 1, dark: .4, float: 1 },
  candy: { top: '#ff9ccb', haze: '#ffe3f1', grass: '#a6e3c4', light: [1.03, .95, 1.02], stars: 0, dark: 0, fall: { color: [1, .54, .76, .9], size: 1, v: [-6, 4, -14] } },
  disco: { top: '#2a0f4d', haze: '#5a1f86', grass: '#3a2f8a', light: [.8, .62, 1.05], stars: 1, dark: 1, party: 1, fall: { color: [1, .82, .12, .9], size: 1.1, v: [10, 10, 16] } },
};
/** The moods that come by themselves; disco has to be earned. */
export const TURNS = ['golden', 'night', 'snow', 'rain', 'mist', 'moon', 'candy', 'night', 'golden'];
