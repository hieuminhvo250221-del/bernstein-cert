module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! A scalar cubic Bézier segment with exact control values and a real parameter. -/

namespace Bernstein

structure Cubic where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  deriving Repr, DecidableEq

namespace Cubic

noncomputable def value (p : Cubic) (x : ℝ) : ℝ :=
  p.a * (1 - x)^3 + 3 * p.b * x * (1 - x)^2 +
    3 * p.c * x^2 * (1 - x) + p.d * x^3

/-- Convert coefficients in *ascending* order of powers. -/
def fromPower (u v w z : ℚ) : Cubic :=
  ⟨u, u + v/3, u + 2*v/3 + w/3, u + v + w + z⟩

theorem fromPower_value (u v w z : ℚ) (x : ℝ) :
    (fromPower u v w z).value x = u + v*x + w*x^2 + z*x^3 := by
  simp only [value, fromPower]
  push_cast
  ring

def mid (p : Cubic) : ℚ := (p.a + 3*p.b + 3*p.c + p.d) / 8

def left (p : Cubic) : Cubic :=
  ⟨p.a, (p.a + p.b)/2, (p.a + 2*p.b + p.c)/4, p.mid⟩

def right (p : Cubic) : Cubic :=
  ⟨p.mid, (p.b + 2*p.c + p.d)/4, (p.c + p.d)/2, p.d⟩

@[simp] theorem value_zero (p : Cubic) : p.value 0 = p.a := by simp [value]
@[simp] theorem value_one (p : Cubic) : p.value 1 = p.d := by simp [value]

theorem left_value (p : Cubic) (x : ℝ) : p.left.value x = p.value (x/2) := by
  simp only [value, left, mid]
  push_cast
  ring

theorem right_value (p : Cubic) (x : ℝ) :
    p.right.value x = p.value ((1+x)/2) := by
  simp only [value, right, mid]
  push_cast
  ring

def InBand (p : Cubic) (l h : ℚ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (l : ℝ) ≤ p.value x ∧ p.value x ≤ (h : ℝ)

def fits (p : Cubic) (l h : ℚ) : Bool :=
  decide (l ≤ p.a ∧ p.a ≤ h ∧ l ≤ p.b ∧ p.b ≤ h ∧
          l ≤ p.c ∧ p.c ≤ h ∧ l ≤ p.d ∧ p.d ≤ h)

private theorem weighted {a b c d t u v w z : ℝ}
    (ha : t ≤ a) (hb : t ≤ b) (hc : t ≤ c) (hd : t ≤ d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (hs : u + v + w + z = 1) :
    t ≤ a*u + b*v + c*w + d*z := by
  calc
    t = t*u + t*v + t*w + t*z := by
      rw [← mul_add, ← mul_add, ← mul_add, hs, mul_one]
    _ ≤ _ := by
      exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha hu)
        (mul_le_mul_of_nonneg_right hb hv)) (mul_le_mul_of_nonneg_right hc hw))
        (mul_le_mul_of_nonneg_right hd hz)

/-- A control polygon inside a closed band encloses the entire real curve. -/
theorem hull {p : Cubic} {l h : ℚ} (ok : p.fits l h = true) : p.InBand l h := by
  simp only [fits, decide_eq_true_eq] at ok
  obtain ⟨ha, ha', hb, hb', hc, hc', hd, hd'⟩ := ok
  intro x hx hx'
  have hy : 0 ≤ 1 - x := sub_nonneg.mpr hx'
  have hu : 0 ≤ (1-x)^3 := by positivity
  have hv : 0 ≤ 3*x*(1-x)^2 := by positivity
  have hw : 0 ≤ 3*x^2*(1-x) := by positivity
  have hz : 0 ≤ x^3 := by positivity
  have hs : (1-x)^3 + 3*x*(1-x)^2 + 3*x^2*(1-x) + x^3 = 1 := by ring
  have lo := weighted (Rat.cast_le (K := ℝ) |>.mpr ha) (Rat.cast_le.mpr hb)
    (Rat.cast_le.mpr hc) (Rat.cast_le.mpr hd) hu hv hw hz hs
  have hi := weighted (neg_le_neg (Rat.cast_le (K := ℝ) |>.mpr ha'))
    (neg_le_neg (Rat.cast_le.mpr hb')) (neg_le_neg (Rat.cast_le.mpr hc'))
    (neg_le_neg (Rat.cast_le.mpr hd')) hu hv hw hz hs
  unfold value
  constructor <;> linarith only [lo, hi]

theorem split_iff (p : Cubic) (l h : ℚ) :
    p.InBand l h ↔ p.left.InBand l h ∧ p.right.InBand l h := by
  constructor
  · intro hp
    constructor
    · intro x hx hx'
      rw [left_value]
      exact hp _ (by linarith) (by linarith)
    · intro x hx hx'
      rw [right_value]
      exact hp _ (by linarith) (by linarith)
  · rintro ⟨hl, hr⟩ x hx hx'
    by_cases half : x ≤ 1/2
    · have H := hl (2*x) (by linarith) (by linarith)
      rwa [left_value, show 2*x/2 = x by ring] at H
    · have H := hr (2*x-1) (by linarith) (by linarith)
      rwa [right_value, show (1+(2*x-1))/2 = x by ring] at H

end Cubic
end Bernstein
