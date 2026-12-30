import Mathlib
namespace Q484.JAppEarly

theorem bench18_B30 {N : ℕ} [NeZero N]
    (c : Fin 3 → Fin 3 → ZMod N)
    (diag : ∀ i, c i i = 0) (skew : ∀ i j, c j i = -c i j)
    (nonzero : ∃ i j, c i j ≠ 0)
    (h : Fin 3 → Fin 3 → ℂ) (symm : ∀ i j, h i j = h j i) :
    ∃ a b : Fin 3 → Fin 3 → ℕ,
      (∀ i j, a i j < N ∧ b i j < N) ∧ a ≠ b ∧
      (∀ i j, (a i j : ZMod N) - (b i j : ZMod N) = c i j) ∧
      (∑ i, ∑ j, (a i j : ℂ) * h i j) =
        ∑ i, ∑ j, (b i j : ℂ) * h i j := by

  let a := fun i j : Fin 3 => if i < j then (c i j).val else 0
  have bound : ∀ i j, a i j < N := by
    intro i j
    unfold a
    split
    · exact ZMod.val_lt _
    · exact NeZero.pos N
  have diff : ∀ i j, (a i j : ZMod N) - (a j i : ZMod N) = c i j := by
    intro i j
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [a, hij, not_lt.mpr hij.le]
    · subst j; simp [diag]
    · simp [a, hij, not_lt.mpr hij.le, skew i j]
  refine ⟨a, fun i j => a j i, fun i j => ⟨bound i j, bound j i⟩, ?_, diff, ?_⟩
  · intro heq
    obtain ⟨i,j,hij⟩ := nonzero
    apply hij
    rw [← diff i j, show a i j = a j i from congrFun (congrFun heq i) j, sub_self]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [symm j i]
end Q484.JAppEarly
