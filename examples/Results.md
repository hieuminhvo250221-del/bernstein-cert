# Certificate search results

Depth counts bisections after any initial cut. Leaves include both sides of a cut.
The grid column tests just 65 equally spaced points using exact arithmetic.
Only proved and refuted rows generate Lean obligations.

| Case | Budget | Cut | Grid | Search | Leaves | Witness x | Value |
| --- | ---: | ---: | --- | --- | ---: | ---: | ---: |
| constant | 0 | – | pass | proved | 1 | – | – |
| falling_line | 0 | – | pass | proved | 1 | – | – |
| smoothstep | 0 | – | pass | proved | 1 | – | – |
| midpoint_touch | 1 | – | pass | proved | 2 | – | – |
| quarter_turn | 2 | – | pass | proved | 4 | – | – |
| budget_short | 1 | – | pass | unknown | – | – | – |
| third_touch | 12 | – | pass | unknown | – | – | – |
| third_cut | 0 | 1/3 | pass | proved | 2 | – | – |
| cubic_contact | 0 | 1/3 | pass | proved | 2 | – | – |
| strict_margin | 6 | – | pass | proved | 5 | – | – |
| upper_touch | 0 | 1/3 | pass | proved | 2 | – | – |
| endpoint | 0 | – | fail | refuted | – | 0 | -1/1000 |
| endpoint_right | 0 | – | fail | refuted | – | 1 | 1001/1000 |
| interior_dip | 3 | – | fail | refuted | – | 3/8 | -1/8 |
| overshoot | 4 | – | fail | refuted | – | 5/16 | 16335/16384 |
| grid_trap | 7 | – | pass | refuted | – | 33/128 | -1/4 |
| grid_short | 6 | – | pass | unknown | – | – | – |
| wrong_cut | 4 | 1/5 | pass | unknown | – | – | – |
