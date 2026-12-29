module

public import Bernstein.Witness
public import Bernstein.Obstruction
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Bernstein

/-- The two segments of a single nonuniform de Casteljau split. -/
def before (p : Cubic) (r : ℚ) : Cubic :=
  ⟨p.a, (1-r)*p.a + r*p.b,
    (1-r)^2*p.a + 2*(1-r)*r*p.b + r^2*p.c, evalRat p r⟩

def after (p : Cubic) (r : ℚ) : Cubic :=
  ⟨evalRat p r, (1-r)^2*p.b + 2*(1-r)*r*p.c + r^2*p.d,
    (1-r)*p.c + r*p.d, p.d⟩

theorem before_value (p : Cubic) (r : ℚ) (x : ℝ) :
    (before p r).value x = p.value (r*x) := by
  simp only [Cubic.value, before, evalRat]
  push_cast
  ring

theorem after_value (p : Cubic) (r : ℚ) (x : ℝ) :
    (after p r).value x = p.value (r + (1-r)*x) := by
  simp only [Cubic.value, after, evalRat]
  push_cast
  ring

def checkCut (l h r : ℚ) (s t : Tree) (p : Cubic) : Bool :=
  decide (0 < r ∧ r < 1) && check l h s (before p r) && check l h t (after p r)

theorem cut_sound {l h r : ℚ} {s t : Tree} {p : Cubic}
    (ok : checkCut l h r s t p = true) : p.InBand l h := by
  simp only [checkCut, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hr, hr'⟩, hs⟩, ht⟩ := ok
  have pos : 0 < (r : ℝ) := by exact_mod_cast hr
  have lt : (r : ℝ) < 1 := by exact_mod_cast hr'
  intro x hx hx'
  by_cases le : x ≤ (r : ℝ)
  · have H := sound hs (x/r) (div_nonneg hx pos.le) ((div_le_one pos).mpr le)
    rwa [before_value, mul_div_cancel₀ _ pos.ne'] at H
  · have gap := sub_pos.mpr lt
    have H := sound ht ((x-r)/(1-r)) (div_nonneg (by linarith) gap.le)
      ((div_le_one gap).mpr (by linarith))
    rwa [after_value, mul_div_cancel₀ _ gap.ne', add_sub_cancel] at H

/-- The obstruction disappears with just two leaves if we cut at the double root. -/
theorem repaired : checkCut 0 4 (1/3) .leaf .leaf (valley 1) = true := by
  decide +kernel

theorem separation :
    ∃ p : Cubic, (∀ t, check 0 4 t p = false) ∧
      checkCut 0 4 (1/3) .leaf .leaf p = true ∧ p.InBand 0 4 :=
  ⟨_, no_tree, repaired, cut_sound repaired⟩

end Bernstein
