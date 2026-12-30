import Mathlib
namespace Q484.PackSeven
open MeasureTheory

theorem bench18_B22 (q : ℕ) (f g : ℕ → ℂ) (A B : ℝ)
    (hf : ∀ k ≤ q, ‖f k‖ ≤ A * B ^ k) (hg : ∀ k ≤ q, ‖g k‖ ≤ B ^ k) :
    ‖∑ k ∈ Finset.range (q + 1), (q.choose k : ℂ) * f k * g (q-k)‖ ≤
      A * (B+B)^q := by
  solve | rfl | assumption | simp_all | omega | ring | positivity | aesop
end Q484.PackSeven
