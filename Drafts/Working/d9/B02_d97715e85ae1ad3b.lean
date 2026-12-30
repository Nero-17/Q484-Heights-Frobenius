import Mathlib

namespace Q484.Quant

theorem bench15_B02 (k u : ℕ) (_hk : 0 < k) (_hu : 0 < u)
    (θ E : ℝ) (_hθ : 0 < θ) (_hθ1 : θ < 1)
    (hE : ((1 + θ) * k) ^ (u - 1) * ((u - 1).factorial : ℝ) < E) :
    ∃ ε : ℝ, 0 < ε ∧
      ((1 + θ) * k + ε) ^ (u - 1) * ((u - 1).factorial : ℝ) < E ∧
      ∀ δ : ℝ, 0 < δ → δ < ε →
        ((1 + θ) * k + δ) ^ (u - 1) * ((u - 1).factorial : ℝ) < E := by
  have hcont : Continuous (fun z : ℝ => ((1 + θ) * k + z) ^ (u - 1) * ((u - 1).factorial : ℝ)) := by fun_prop
  have hev := hcont.continuousAt (x := (0 : ℝ)) |>.eventually (gt_mem_nhds (show ((1 + θ) * k + (0:ℝ)) ^ (u - 1) * ((u - 1).factorial : ℝ) < E by simpa using hE))
  obtain ⟨s, hs, hsball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨s/2, by positivity, hsball (y := s/2) ?_, ?_⟩
  · rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < s/2)]
    linarith
  · intro δ hδ hd
    apply hsball
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
    linarith

end Q484.Quant
