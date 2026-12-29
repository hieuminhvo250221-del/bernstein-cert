import Bernstein

open Bernstein

-- A control point outside the band does not justify a negative answer.
example : check 0 1 .leaf (Cubic.fromPower 1 (-4) 4 0) = false := by decide +kernel

-- A missing right refinement invalidates the tree.
example : check 0 1 (.fork (.fork .leaf .leaf) .leaf)
    (Cubic.fromPower 0 9 (-24) 16) = false := by decide +kernel

-- Reject malformed cut positions even for a constant function.
example : checkCut 0 1 2 .leaf .leaf (Cubic.fromPower 0 0 0 0) = false := by decide +kernel

-- A violation outside the parameter domain cannot refute the claim.
example : violation 0 1 2 (Cubic.fromPower 0 1 0 0) = false := by decide +kernel

-- Replacing an exact violating point with the nearest coarse grid point fails.
example : violation 0 9025 (32/128) (Cubic.fromPower (4355/4) (-8448) 16384 0) = false := by
  decide +kernel

example : checkCut 0 4 (1/5) .leaf .leaf (valley 1) = false := by decide +kernel
