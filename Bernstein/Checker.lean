module

public import Bernstein.Core

@[expose] public section

namespace Bernstein

/-- Only the partition shape travels across the trust boundary. -/
inductive Tree where
  | leaf
  | fork (left right : Tree)
  deriving Repr, DecidableEq

def Tree.depth : Tree → ℕ
  | .leaf => 0
  | .fork s t => max s.depth t.depth + 1

def check (l h : ℚ) : Tree → Cubic → Bool
  | .leaf, p => p.fits l h
  | .fork s t, p => check l h s p.left && check l h t p.right

theorem sound {l h : ℚ} {t : Tree} {p : Cubic} (ok : check l h t p = true) :
    p.InBand l h := by
  induction t generalizing p with
  | leaf => exact Cubic.hull ok
  | fork s t ihs iht =>
    rw [check, Bool.and_eq_true] at ok
    exact (p.split_iff l h).mpr ⟨ihs ok.1, iht ok.2⟩

/-- Early exit on success, otherwise explore both halves within the depth budget. -/
def search (l h : ℚ) : ℕ → Cubic → Bool
  | 0, p => p.fits l h
  | n+1, p => p.fits l h || (search l h n p.left && search l h n p.right)

/-- The search is complete for the certificate language at each fixed depth. -/
theorem search_iff (l h : ℚ) (n : ℕ) (p : Cubic) :
    search l h n p = true ↔ ∃ t, t.depth ≤ n ∧ check l h t p = true := by
  induction n generalizing p with
  | zero =>
    constructor
    · exact fun ok => ⟨.leaf, le_rfl, ok⟩
    · rintro ⟨t, hd, ok⟩
      cases t
      · exact ok
      · simp [Tree.depth] at hd
  | succ n ih =>
    rw [search, Bool.or_eq_true, Bool.and_eq_true, ih, ih]
    constructor
    · rintro (ok | ⟨⟨s, hs, os⟩, ⟨t, ht, ot⟩⟩)
      · exact ⟨.leaf, Nat.zero_le _, ok⟩
      · exact ⟨.fork s t, Nat.succ_le_succ (max_le hs ht),
          by simp only [check, os, ot, Bool.and_self]⟩
    · rintro ⟨t, hd, ok⟩
      cases t with
      | leaf => exact Or.inl ok
      | fork s t =>
        rw [check, Bool.and_eq_true] at ok
        have bound := max_le_iff.mp (Nat.le_of_succ_le_succ hd)
        exact Or.inr ⟨⟨s, bound.1, ok.1⟩, ⟨t, bound.2, ok.2⟩⟩

theorem search_sound {l h : ℚ} {n : ℕ} {p : Cubic} (ok : search l h n p = true) :
    p.InBand l h := by
  obtain ⟨_, _, ht⟩ := (search_iff l h n p).mp ok
  exact sound ht

theorem search_mono {l h : ℚ} {m n : ℕ} {p : Cubic} (hmn : m ≤ n)
    (ok : search l h m p = true) : search l h n p = true := by
  obtain ⟨t, hd, ht⟩ := (search_iff l h m p).mp ok
  exact (search_iff l h n p).mpr ⟨t, hd.trans hmn, ht⟩

end Bernstein
