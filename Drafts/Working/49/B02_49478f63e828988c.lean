import Mathlib

namespace Q484.Quant

theorem bench15_B02 (k u : ℕ) (_hk : 0 < k) (_hu : 0 < u)
    (θ E : ℝ) (_hθ : 0 < θ) (_hθ1 : θ < 1)
    (hE : ((1 + θ) * k) ^ (u - 1) * ((u - 1).factorial : ℝ) < E) :
    ∃ ε : ℝ, 0 < ε ∧
      ((1 + θ) * k + ε) ^ (u - 1) * ((u - 1).factorial : ℝ) < E ∧
      ∀ δ : ℝ, 0 < δ → δ < ε →
        ((1 + θ) * k + δ) ^ (u - 1) * ((u - 1).factorial : ℝ) < E := by
  have hcont : Continuous (fun t : ℝ => ((1 + θ) * k + t) ^ (u - 1) * ((u - 1).factorial : ℝ)) := by fun_prop
  obtain ⟨a, ha, hall⟩ := Metric.eventually_nhds_iff.mp (hcont.continuousAt.eventually (gt_mem_nhds (show ((1 + θ) * k + (0 : ℝ)) ^ (u - 1) * ((u - 1).factorial : ℝ) < E by simpa using hE)))
  refine ⟨a/2, by linarith, hall ?_, ?_⟩
  · rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < a/2)]
    linarith
  · intro δ hδ hδε
    apply hall
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
    linarith

end Q484.Quant
