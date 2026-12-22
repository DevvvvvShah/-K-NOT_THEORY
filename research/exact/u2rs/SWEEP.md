# Parameter sweep at N = 44 (issue #4)

A reduced sweep: one parameter at a time around `--preset rcMain` (split 12, hi 24, gwlim 100000).
Each run takes the same fraction of the tasks (60 of 348603 at split 12, `-perm affine-phi-v1`), two
threads, user CPU seconds. Two rounds; the machine was busier in the first.

| split | hi | gwlim | round 1 | round 2 | words |
|---|---|---|---|---|---|
| 12 | 24 | 100000 | 285.7 | 238.0 | 2055 |
| 12 | 26 | 100000 | 294.4 | 247.3 | same |
| 12 | 28 | 100000 | 320.1 | 235.1 | same |
| 12 | 30 | 100000 | 289.9 | 228.7 | same |
| 12 | 24 | 50000 | 268.4 | 223.7 | same |
| 12 | 24 | 25000 | 232.2 | 216.7 | same |
| 13 | 24 | 100000 | 336.5 | 282.8 | other tasks |
| 14 | 24 | 100000 | 279.2 | 225.5 | other tasks |

* `hi`: no effect beyond the noise.
* `gwlim` 25000: 9% to 19% less CPU on this sample, with the same words.
* `split`: a sample at another split is another set of tasks, so these rows compare only as rough
  estimates of a full run (round 2: 384, 457 and 364 CPU hours for split 12, 13, 14). No clear winner.

**No default is changed.** Still needed before changing `gwlim`: identical words over complete runs (not
done, about 400 CPU hours each at N = 44). Not swept: N = 48, and combinations of parameters.
