import Mathlib
namespace JTShiftRare

theorem bench18_B26 {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    (B : Finset G) (k : ℕ) (p : ℝ)
    (h : (B.card : ℝ) / Fintype.card G ≤ p) :
    (Fintype.card {x : Fin k → G // ∀ i, x i ∈ B} : ℝ) /
      Fintype.card (Fin k → G) ≤ p ^ k := by
  solve | rfl | assumption | simp_all | omega | ring | positivity | aesop
end JTShiftRare
