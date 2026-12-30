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
  have ho := isOpen_lt hcont (continuous_const (y := E))
  obtain ⟨a, ha, hb⟩ := Metric.isOpen_iff.mp ho 0 (by simpa using hE)
  refine ⟨a/2, by linarith, hb ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < a/2)]
    linarith
  · intro δ hd he
    apply hb
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hd]
    linarith

end Q484.Quant
