import Mathlib

namespace Q484.Quant

theorem bench15_B02 (k u : ℕ) (_hk : 0 < k) (_hu : 0 < u)
    (θ E : ℝ) (_hθ : 0 < θ) (_hθ1 : θ < 1)
    (hE : ((1 + θ) * k) ^ (u - 1) * ((u - 1).factorial : ℝ) < E) :
    ∃ ε : ℝ, 0 < ε ∧
      ((1 + θ) * k + ε) ^ (u - 1) * ((u - 1).factorial : ℝ) < E ∧
      ∀ δ : ℝ, 0 < δ → δ < ε →
        ((1 + θ) * k + δ) ^ (u - 1) * ((u - 1).factorial : ℝ) < E := by
  let f : ℝ → ℝ := fun d => ((1 + θ) * k + d) ^ (u - 1) * ((u - 1).factorial : ℝ)
  have ho : IsOpen {d : ℝ | f d < E} := isOpen_lt (by unfold f; fun_prop) continuous_const
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho 0 (by change f 0 < E; simpa [f] using hE)
  have haux : ∀ d : ℝ, 0 < d → d < r → f d < E := by
    intro d hd hrd
    apply hsub
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hd] using hrd
  exact ⟨r/2, by linarith, haux _ (by linarith) (by linarith), fun d hd hd' => haux d hd (by linarith)⟩
end Q484.Quant
