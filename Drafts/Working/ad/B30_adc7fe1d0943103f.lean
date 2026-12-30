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
  let a : Fin 3 → Fin 3 → ℕ := fun i j => if i < j then (c i j).val else 0
  have hd : ∀ i j, (a i j : ZMod N) - (a j i : ZMod N) = c i j := by
    intro i j
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [a, hij, not_lt_of_ge hij.le]
    · subst j
      simp [diag]
    · simp [a, hij, not_lt_of_ge hij.le, skew i j]
  refine ⟨a, fun i j => a j i, ?_, ?_, hd, ?_⟩
  · have ha : ∀ i j, a i j < N := by
      intro i j
      unfold a
      split
      · exact ZMod.val_lt _
      · exact NeZero.pos N
    exact fun i j => ⟨ha i j, ha j i⟩
  · intro he
    obtain ⟨i,j,hij⟩ := nonzero
    have h : a i j = a j i := congrFun (congrFun he i) j
    exact hij (by rw [← hd i j, h, sub_self])
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [symm j i]))
end Q484.JAppEarly
