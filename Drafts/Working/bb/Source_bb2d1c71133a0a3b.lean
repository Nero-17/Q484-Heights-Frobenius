import Mathlib
namespace Q484.PackSeven
open Filter Topology Metric

theorem bench18_B21 {X L Y : Type} [PseudoMetricSpace X] [NormedAddCommGroup L] [Finite Y]
    (origin : X) (a : Y → X → L) (ha : ∀ i, ContinuousAt (a i) origin)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ closedBall origin r, ∀ i,
      ‖a i x - a i origin‖ < δ := by

  have h : ∀ᶠ x in 𝓝 origin, ∀ i, ‖a i x - a i origin‖ < δ := by
    apply eventually_all.mpr
    intro i
    simpa only [Metric.mem_ball, dist_eq_norm] using
      (ha i).eventually (Metric.ball_mem_nhds (a i origin) hδ)
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  exact ⟨r, hr, fun x hx => hsub hx⟩
end Q484.PackSeven
