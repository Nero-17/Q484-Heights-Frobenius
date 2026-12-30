import Mathlib

namespace Q484.Unnumbered20

theorem earlyN5RegisterBit33 (b s l : ℕ) (t : Fin l → Fin (b*s) × Bool) :
    let r := fun j : Fin l => ((finProdFinEquiv (m := b) (n := s)).symm (t j).1).2.val
    (s = 0 → l = 0) ∧
    ∀ j : Fin l, 1 ≤ r j + 1 ∧ r j + 1 ≤ s ∧
      (2 : ℤ)^(r j + 1 - 1) = (2 : ℤ)^(r j) := by
  intro r
  have hr (j : Fin l) : r j < s :=
    ((finProdFinEquiv (m := b) (n := s)).symm (t j).1).2.isLt
  constructor
  · intro hs
    by_contra hl
    have h := hr ⟨0, Nat.pos_of_ne_zero hl⟩
    omega
  · intro j
    exact ⟨Nat.succ_pos _, hr j, by simp⟩

end Q484.Unnumbered20
