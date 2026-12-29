module

public import Bernstein.Checker

@[expose] public section

namespace Bernstein
namespace Cubic

/-- A bound on the three first differences of the control polygon. -/
def Flat (p : Cubic) (r : ℚ) : Prop :=
  -r ≤ p.b - p.a ∧ p.b - p.a ≤ r ∧
  -r ≤ p.c - p.b ∧ p.c - p.b ≤ r ∧
  -r ≤ p.d - p.c ∧ p.d - p.c ≤ r

def mesh (p : Cubic) : ℚ :=
  max |p.b - p.a| (max |p.c - p.b| |p.d - p.c|)

theorem flat_iff (p : Cubic) (r : ℚ) : p.Flat r ↔ p.mesh ≤ r := by
  simp only [Flat, mesh, max_le_iff, abs_le, and_assoc]

/-- Each new edge is half a convex combination of old edges. -/
theorem contract {p : Cubic} {r : ℚ} (hf : p.Flat r) :
    p.left.Flat (r/2) ∧ p.right.Flat (r/2) := by
  rcases hf with ⟨ha, hb, hc, hd, he, hf⟩
  simp only [Flat, left, right, mid]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> linarith

/-- Each interior control is one edge away from a known endpoint. -/
theorem fits_of_margin {p : Cubic} {l h ε : ℚ} (hf : p.Flat ε)
    (safe : p.InBand (l + ε) (h - ε)) : p.fits l h = true := by
  have a := safe 0 le_rfl zero_le_one
  have d := safe 1 zero_le_one le_rfl
  rw [value_zero] at a
  rw [value_one] at d
  have ha : l + ε ≤ p.a ∧ p.a ≤ h - ε := by exact_mod_cast a
  have hd : l + ε ≤ p.d ∧ p.d ≤ h - ε := by exact_mod_cast d
  rcases hf with ⟨h₁, h₂, _, _, h₃, h₄⟩
  rw [fits, decide_eq_true_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end Cubic

/-- A quantitative depth bound. No compactness argument or numerical tolerance is used. -/
theorem depth_bound {p : Cubic} {l h ε : ℚ} (n : ℕ)
    (safe : p.InBand (l + ε) (h - ε)) (small : p.mesh ≤ ε * 2^n) :
    search l h n p = true := by
  induction n generalizing p with
  | zero =>
    simp only [pow_zero, mul_one] at small
    exact Cubic.fits_of_margin ((p.flat_iff ε).mpr small) safe
  | succ n ih =>
    have halves := Cubic.contract ((p.flat_iff _).mpr small)
    rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ (by norm_num : (2:ℚ) ≠ 0)] at halves
    have sub := (p.split_iff _ _).mp safe
    rw [search, Bool.or_eq_true, Bool.and_eq_true]
    exact Or.inr ⟨ih sub.1 ((p.left.flat_iff _).mp halves.1),
                  ih sub.2 ((p.right.flat_iff _).mp halves.2)⟩

theorem margin_complete {p : Cubic} {l h ε : ℚ} (pos : 0 < ε)
    (safe : p.InBand (l + ε) (h - ε)) : ∃ n, search l h n p = true := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (p.mesh / ε) (by norm_num : (1:ℚ) < 2)
  exact ⟨n, depth_bound n safe (by rw [mul_comm]; exact ((div_lt_iff₀ pos).mp hn).le)⟩

end Bernstein
