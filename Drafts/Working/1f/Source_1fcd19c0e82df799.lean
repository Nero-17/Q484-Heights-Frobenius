import Mathlib

namespace Q484.Quant

theorem bench15_B02 (k u : ℕ) (_hk : 0 < k) (_hu : 0 < u)
    (θ E : ℝ) (_hθ : 0 < θ) (_hθ1 : θ < 1)
    (hE : ((1 + θ) * k) ^ (u - 1) * ((u - 1).factorial : ℝ) < E) :
    ∃ ε : ℝ, 0 < ε ∧
      ((1 + θ) * k + ε) ^ (u - 1) * ((u - 1).factorial : ℝ) < E ∧
      ∀ δ : ℝ, 0 < δ → δ < ε →
        ((1 + θ) * k + δ) ^ (u - 1) * ((u - 1).factorial : ℝ) < E := by
  have ho : IsOpen {d : ℝ | ((1 + θ) * k + d) ^ (u - 1) * ((u - 1).factorial : ℝ) < E} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp ho 0 (by simpa using hE)
  have hh : ∀ d : ℝ, 0 < d → d < r → ((1 + θ) * k + d) ^ (u - 1) * ((u - 1).factorial : ℝ) < E := by
    intro d hd he
    apply hs
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hd] using he
  exact ⟨r / 2, by linarith, hh _ (by linarith) (by linarith), fun d hd he => hh d hd (by linarith)⟩
end Q484.Quant
