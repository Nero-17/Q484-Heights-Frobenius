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
  classical
  let a : Fin 3 → Fin 3 → ℕ := fun i j => if i < j then (c i j).val else 0
  have diff : ∀ i j, (a i j : ZMod N) - (a j i : ZMod N) = c i j := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [a, h, not_lt.mpr h.le]
    · subst j; simp [diag]
    · simp [a, h, not_lt.mpr h.le, skew j i]
  have bound : ∀ i j, a i j < N := by
    intro i j
    unfold a
    split
    · exact ZMod.val_lt _
    · exact NeZero.pos N
  refine ⟨a, fun i j => a j i, fun i j => ⟨bound i j, bound j i⟩, ?_, diff, ?_⟩
  · intro he
    obtain ⟨i, j, hij⟩ := nonzero
    have ha : a i j = a j i := congrFun (congrFun he i) j
    exact hij (by rw [← diff i j, ha, sub_self])
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [symm j i]
end Q484.JAppEarly
