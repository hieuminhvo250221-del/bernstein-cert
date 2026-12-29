module

public import Bernstein.Checker

@[expose] public section

namespace Bernstein

def evalRat (p : Cubic) (x : ℚ) : ℚ :=
  p.a * (1 - x)^3 + 3 * p.b * x * (1 - x)^2 +
    3 * p.c * x^2 * (1 - x) + p.d * x^3

theorem eval_cast (p : Cubic) (x : ℚ) : (evalRat p x : ℝ) = p.value x := by
  unfold evalRat Cubic.value
  push_cast
  rfl

/-- A negative certificate must give a point in the original domain. -/
def violation (l h : ℚ) (x : ℚ) (p : Cubic) : Bool :=
  decide (0 ≤ x ∧ x ≤ 1 ∧ (evalRat p x < l ∨ h < evalRat p x))

theorem refute {l h x : ℚ} {p : Cubic} (bad : violation l h x p = true) :
    ¬ p.InBand l h := by
  rw [violation, decide_eq_true_eq] at bad
  obtain ⟨hx, hx', out⟩ := bad
  intro ok
  have inside := ok (x : ℝ) (by exact_mod_cast hx) (by exact_mod_cast hx')
  rw [← eval_cast] at inside
  have bounds : l ≤ evalRat p x ∧ evalRat p x ≤ h := by exact_mod_cast inside
  exact out.elim (not_lt.mpr bounds.1) (not_lt.mpr bounds.2)

end Bernstein
