# Bernstein Cert

[![Verify](https://github.com/hieuminhvo250221-del/bernstein-cert/actions/workflows/verify.yml/badge.svg)](https://github.com/hieuminhvo250221-del/bernstein-cert/actions/workflows/verify.yml)

**Can a cubic leave a prescribed range between two measurements?** Python searches for a partition or a violating point using rational arithmetic. Lean 4 proves the resulting claim about every real input in $[0,1]$, or checks a counterexample. The search can also return `unknown`.

![Two pitfalls in checking a polynomial range](docs/comparison.svg)

**Left.** The control polygon dips below zero even though the polynomial is nonnegative. [A Lean proof](Bernstein/Obstruction.lean) shows that **every finite midpoint subdivision tree fails** on this example. [One cut at 1/3](Bernstein/Cut.lean) certifies the same bound with two leaves.

**Right.** All 65 equally spaced samples pass. Exactly between samples 16 and 17, the value is $-1/4$. See [the checked witness](examples/Replay.lean) and [the full results](examples/Results.md).

## Review the mathematics

| Question | Formal result | Source |
| --- | --- | --- |
| Do the controls represent the input polynomial? | `fromPower_value` proves the conversion for all real arguments. | [Core](Bernstein/Core.lean) |
| Why trust a partition? | `hull`, `split_iff` and `sound` establish coverage and enclosure. | [Checker](Bernstein/Checker.lean) |
| Could search miss a smaller tree? | `search_iff` characterizes success by existence of a tree of depth at most $n$. | [Checker](Bernstein/Checker.lean) |
| How deep is enough? | `depth_bound` and `margin_complete` quantify the role of a positive margin. | [Convergence](Bernstein/Convergence.lean) |
| What if the true minimum equals the lower bound? | `alternating`, `no_tree` and `separation` exhibit a limitation and a repair. | [Obstruction](Bernstein/Obstruction.lean) · [Cut](Bernstein/Cut.lean) |
| Is an alleged counterexample valid? | `refute` checks the domain and a strict bound violation. | [Witness](Bernstein/Witness.lean) |

The input is $p(x)=u+vx+wx^2+zx^3$ with rational coefficients and rational bounds $L,H$. Writing $D$ for the largest absolute difference of adjacent Bernstein controls, the verified sufficient condition is

$$
(\forall x\in[0,1],\quad L+\varepsilon\le p(x)\le H-\varepsilon)
\quad\land\quad D\le 2^n\varepsilon
\quad\Longrightarrow\quad \text{search succeeds by depth }n.
$$

Midpoint subdivision halves the edge bound. At depth $n$, each interior control is at most $\varepsilon$ from the nearer endpoint control, and both endpoints are values of the curve. This gives a stopping guarantee whenever a positive rational margin is available. See the [proof exercises and review notes](docs/Exercises.md).

## Reproduce

Use Python 3.10+ (standard library), Bash, Git and [Elan](https://github.com/leanprover/elan). Lean and Mathlib are pinned to v4.36.0. From a fresh checkout run

```bash
lake exe cache get Mathlib.Algebra.Order.Archimedean.Real.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.NormNum Mathlib.Tactic.Positivity Mathlib.Tactic.FieldSimp
bash verify.sh
```

The suite checks 8 Python tests, including 625 small coefficient tuples, rebuilds the Lean modules, checks rejected certificates and audits the axioms of 30 public library theorems and 14 concrete results. The allowlist is `propext`, `Classical.choice` and `Quot.sound`. Concrete proofs use `decide +kernel`.

Run the optional numerical cross-check with `octave --quiet --eval "addpath('matlab'); check_extrema"` or call `check_extrema` from MATLAB after adding the folder. The script evaluates the endpoints and real derivative roots in floating point. CI uses GNU Octave.

## Try a new claim

Save this array as `input.json`. Supply coefficients in ascending order and express rational numbers as strings.

```json
[{"id":"contact","power":["1","-6","9","0"],"band":["0","4"],"depth":0,"cut":"1/3"}]
```

```bash
python3 -m certbench --cases input.json --out scratch
lake env lean scratch/Replay.lean
```

Remove the optional cut to see an inconclusive result. The budget ranges from 0 to 16 bisections along each path after the initial cut. A candidate tree encodes only its shape. Lean recomputes the controls, requires both branches and checks all bounds. A negative witness supplies a rational input in the original interval.

## Evidence and scope

The [18 cases](cases.json) yield **9 proofs, 5 refutations and 4 inconclusive searches**. The latter produce no theorem. The [8 Lean exercises](docs/Exercises.md) have standalone reference proofs. All cases are synthetic. No model accuracy or human performance is measured.

The formal guarantees concern the Lean definitions and the statements in [Replay.lean](examples/Replay.lean). Python parsing, search, translation from JSON and numerical cross-checks are outside the proof. Compare the emitted coefficients and bounds with the input when reviewing a new claim. The method covers scalar polynomials of degree at most three. The optional rational cut is supplied by the caller.

This is an AI-assisted formalization and software project. The mathematical techniques are classical. Background reading includes [Smith et al., *Kodiak*, §2](https://shemesh.larc.nasa.gov/fm/papers/NASA-TM-2015-218776.pdf) on Bernstein enclosures and [SageMath's polynomial subdivision documentation](https://doc.sagemath.org/html/en/reference/polynomial_rings/sage/rings/polynomial/real_roots.html).
