import Bernstein.Witness
open Bernstein
example : (Cubic.fromPower 1 (-4) 4 0).InBand 0 1 := by
  apply sound (t := .fork .leaf .leaf)
  decide +kernel

example : ¬ (Cubic.fromPower 1 (-6) 8 0).InBand 0 4 := by
  apply refute (x := 3/8)
  decide +kernel
