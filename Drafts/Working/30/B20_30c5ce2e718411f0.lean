import Mathlib
namespace Q484.PackSeven

theorem bench18_B20 {ι : Type*} [Fintype ι]
    (c d w : ι → ℂ) (ε B : ℝ)
    (hc : ∀ i, ‖c i - d i‖ ≤ ε) (hw : ∀ i, ‖w i‖ ≤ B) :
    ‖(∑ i, c i * w i) - (∑ i, d i * w i)‖ ≤
      (Fintype.card ι : ℝ) * ε * B := by
  solve | rfl | assumption | simp_all | omega | ring | positivity | aesop
end Q484.PackSeven
