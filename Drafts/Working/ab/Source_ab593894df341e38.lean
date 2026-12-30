import Mathlib

namespace Q484.Quant

theorem bench15_B02 (k u : ℕ) (_hk : 0 < k) (_hu : 0 < u)
    (θ E : ℝ) (_hθ : 0 < θ) (_hθ1 : θ < 1)
    (hE : ((1 + θ) * k) ^ (u - 1) * ((u - 1).factorial : ℝ) < E) :
    ∃ ε : ℝ, 0 < ε ∧
      ((1 + θ) * k + ε) ^ (u - 1) * ((u - 1).factorial : ℝ) < E ∧
      ∀ δ : ℝ, 0 < δ → δ < ε →
        ((1 + θ) * k + δ) ^ (u - 1) * ((u - 1).factorial : ℝ) < E := by

  let f : ℝ → ℝ := fun t => ((1 + θ) * k + t) ^ (u - 1) * ((u - 1).factorial : ℝ)
  have hf : Continuous f := by unfold f; fun_prop
  have ho : IsOpen {t | f t < E} := isOpen_lt hf continuous_const
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp ho 0 (by simpa [f] using hE)
  have hh : ∀ t : ℝ, 0 < t → t < r → f t < E := by
    intro t ht htr
    apply h
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
  exact ⟨r/2, by linarith, hh _ (by linarith) (by linarith), fun t ht htr => hh t ht (by linarith)⟩
end Q484.Quant
