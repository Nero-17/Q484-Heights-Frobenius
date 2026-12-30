import Mathlib

namespace Q484.Quant

theorem bench15_B02 (k u : ℕ) (_hk : 0 < k) (_hu : 0 < u)
    (θ E : ℝ) (_hθ : 0 < θ) (_hθ1 : θ < 1)
    (hE : ((1 + θ) * k) ^ (u - 1) * ((u - 1).factorial : ℝ) < E) :
    ∃ ε : ℝ, 0 < ε ∧
      ((1 + θ) * k + ε) ^ (u - 1) * ((u - 1).factorial : ℝ) < E ∧
      ∀ δ : ℝ, 0 < δ → δ < ε →
        ((1 + θ) * k + δ) ^ (u - 1) * ((u - 1).factorial : ℝ) < E := by

  have ho : IsOpen {t : ℝ | ((1 + θ) * k + t) ^ (u - 1) * ((u - 1).factorial : ℝ) < E} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho 0 (by simpa using hE)
  refine ⟨r/2, by linarith, hsub ?_, fun δ hd he => hsub ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < r/2)]
    linarith
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hd]
    linarith
end Q484.Quant
