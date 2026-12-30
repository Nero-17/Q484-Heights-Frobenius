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
  have ho : IsOpen {t | f t < E} := isOpen_lt (by unfold f; fun_prop) continuous_const
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp ho 0 (by simpa [f] using hE)
  have step : ∀ t : ℝ, 0 < t → t < r → f t < E := by
    intro t ht ht'
    apply hs
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht] using ht'
  exact ⟨r/2, by linarith, step _ (by linarith) (by linarith), fun t ht h => step t ht (by linarith)⟩
end Q484.Quant
