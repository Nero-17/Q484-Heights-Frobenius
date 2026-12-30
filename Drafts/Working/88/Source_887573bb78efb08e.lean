import Mathlib
namespace Q484.PackSeven
open Filter Topology Metric

theorem bench18_B21 {X L Y : Type} [PseudoMetricSpace X] [NormedAddCommGroup L] [Finite Y]
    (origin : X) (a : Y → X → L) (ha : ∀ i, ContinuousAt (a i) origin)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ closedBall origin r, ∀ i,
      ‖a i x - a i origin‖ < δ := by
  have h : ∀ᶠ x in 𝓝 origin, ∀ i, ‖a i x - a i origin‖ < δ := by
    apply Filter.eventually_all.mpr
    intro i
    simpa only [dist_eq_norm] using (Metric.continuousAt_iff'.mp (ha i) δ hδ)
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨r / 2, half_pos hr, fun x hx => hs ?_⟩
  exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (half_lt_self hr))
end Q484.PackSeven
