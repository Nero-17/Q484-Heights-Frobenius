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
  solve | rfl | assumption | simp_all | omega | ring | positivity | aesop
end Q484.JAppEarly
