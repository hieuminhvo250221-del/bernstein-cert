module

public import Bernstein.Checker

@[expose] public section

namespace Bernstein

/-- (3x - 1)^2 and its reflection, scaled by s. -/
def valley (s : ℚ) : Cubic := ⟨s, -s, 0, 4*s⟩
def mirror (s : ℚ) : Cubic := ⟨4*s, 0, -s, s⟩

theorem valley_value (x : ℝ) : (valley 1).value x = (3*x-1)^2 := by
  simp [Cubic.value, valley]
  ring

theorem valley_safe : (valley 1).InBand 0 4 := by
  intro x hx hx'
  rw [valley_value]
  norm_num
  constructor
  · exact sq_nonneg _
  · nlinarith [mul_nonneg hx (sub_nonneg.mpr hx')]

theorem valley_left (s : ℚ) : (valley s).left = mirror (s/4) := by
  simp [Cubic.left, Cubic.mid, valley, mirror]
  constructor <;> try constructor
  all_goals ring

theorem mirror_right (s : ℚ) : (mirror s).right = valley (s/4) := by
  simp [Cubic.right, Cubic.mid, valley, mirror]
  constructor <;> try constructor
  all_goals ring

/-- Follow the unique child containing the zero. The bad control changes sides. -/
theorem alternating (n : ℕ) (s : ℚ) (hs : 0 < s) :
    search 0 4 n (valley s) = false ∧ search 0 4 n (mirror s) = false := by
  induction n generalizing s with
  | zero => simp [search, Cubic.fits, valley, mirror, not_le.mpr (neg_neg_of_pos hs)]
  | succ n ih =>
    obtain ⟨hl, hr⟩ := ih (s/4) (by positivity)
    have a : (valley s).fits 0 4 = false := by
      simp [Cubic.fits, valley, not_le.mpr (neg_neg_of_pos hs)]
    have b : (mirror s).fits 0 4 = false := by
      simp [Cubic.fits, mirror, not_le.mpr (neg_neg_of_pos hs)]
    simp [search, a, b, valley_left, mirror_right, hl, hr]

theorem no_tree (t : Tree) : check 0 4 t (valley 1) = false := by
  by_contra! ok
  have found := (search_iff 0 4 t.depth (valley 1)).mpr ⟨t, le_rfl, by simpa using ok⟩
  rw [(alternating t.depth 1 one_pos).1] at found
  contradiction

theorem incomplete : ∃ p : Cubic, p.InBand 0 4 ∧ ∀ t, check 0 4 t p = false :=
  ⟨_, valley_safe, no_tree⟩

end Bernstein
