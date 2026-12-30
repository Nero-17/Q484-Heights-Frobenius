import Mathlib
namespace Q484.PackSeven
open Filter Topology Metric

theorem bench18_B21 {X L Y : Type} [PseudoMetricSpace X] [NormedAddCommGroup L] [Finite Y]
    (origin : X) (a : Y → X → L) (ha : ∀ i, ContinuousAt (a i) origin)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ closedBall origin r, ∀ i,
      ‖a i x - a i origin‖ < δ := by
  solve | rfl | assumption | simp_all | omega | ring | positivity | aesop
end Q484.PackSeven
