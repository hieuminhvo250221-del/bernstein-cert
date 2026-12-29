# Proof completion and review

Each exercise keeps the imports, definitions and preceding lemmas of one Lean module. The generator stops at the selected theorem header and removes the reference proof and everything that follows. No reference module containing the target is imported into its exercise.

## Practice

After the initial build, choose a name from the table and run

```sh
python3 -m certbench.tasks depth_bound
# Replace the placeholder tactic in scratch/depth_bound.lean
lake env lean -DwarningAsError=true scratch/depth_bound.lean
```

The generator refuses to overwrite an existing exercise. Use `python3 -m certbench.tasks --references` to compile all eight extracted reference solutions in isolation. The generator targets the layout of these source files. It is a practice aid, with public answers and no hidden test set.

| Task | Goal | Key review question | Reference |
| --- | --- | --- | --- |
| `split_iff` | Transport the real interval specification across bisection in both directions. | Are the inverse coordinates legal at the shared endpoint? | [Core](../Bernstein/Core.lean) |
| `sound` | Prove acceptance implies enclosure for any finite tree. | Does induction generalize over the segment? | [Checker](../Bernstein/Checker.lean) |
| `search_iff` | Prove depth-bounded certificate existence is equivalent to search success. | Can an early leaf witness success at a larger budget? | [Checker](../Bernstein/Checker.lean) |
| `contract` | Prove the first-difference bound contracts by half on both children. | Are the two edges adjacent to the join bounded? | [Convergence](../Bernstein/Convergence.lean) |
| `depth_bound` | Convert a uniform margin into a sufficient depth. | Does the argument keep the same margin on both restricted domains? | [Convergence](../Bernstein/Convergence.lean) |
| `alternating` | Prove midpoint failure at every depth. | Does the invariant cover both orientations and every positive scale? | [Obstruction](../Bernstein/Obstruction.lean) |
| `refute` | Transport an exact rational violation to the negation of the real claim. | Is the witness in the closed unit interval? | [Witness](../Bernstein/Witness.lean) |
| `cut_sound` | Transport a certificate through a rational split. | Which strict inequalities justify division by the two widths? | [Cut](../Bernstein/Cut.lean) |

## Review rubric

1. Keep the imports, definitions, hypotheses and claim fixed. Inspect the diff before compiling a proposed proof.
2. Require successful elaboration and kernel checking. Reject proof holes, new axioms, unchecked native evaluation and imports of a completed solution. Check dependencies with `#print axioms` on the fully qualified theorem.
3. Require an explanation of the invariant, the boundary case and the role of each assumption. Record the first invalid inference when rejecting a proposed argument.
4. Treat generated Lean code as executable input. Review it or isolate it before running. This repository tests its own reference proofs only.

## Three worked review decisions

**“Positive samples imply a positive curve.”** Reject. For $p(x)=(128x-33)^2-1/4$, each grid point $i/64$ gives an odd integer inside the square, so every grid value is at least $3/4$. At $33/128$ the square is zero. [Replay](../examples/Replay.lean) checks the violating point exactly.

**“One negative control refutes the range.”** Reject. The polynomial $(3x-1)^2$ has cubic controls $(1,-1,0,4)$. A negative control invalidates a sufficient test. It supplies no input at which the curve is negative. In fact the entire range lies in $[0,4]$.

**“Refine until this zero is isolated.”** Reject for finite bisection. Write $V_s=(s,-s,0,4s)$ and $M_s=(4s,0,-s,s)$. The left child of $V_s$ is $M_{s/4}$ and the right child of $M_s$ is $V_{s/4}$. Either has a negative control for $s>0$. Induction carries both orientations. A cut at $1/3$ instead gives $(1,0,0,0)$ and $(0,0,0,4)$, which both pass.
