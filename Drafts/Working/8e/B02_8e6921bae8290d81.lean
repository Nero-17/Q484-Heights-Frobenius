import Mathlib

namespace Q484.Quant

theorem bench15_B02 (k u : ℕ) (_hk : 0 < k) (_hu : 0 < u)
    (θ E : ℝ) (_hθ : 0 < θ) (_hθ1 : θ < 1)
    (hE : ((1 + θ) * k) ^ (u - 1) * ((u - 1).factorial : ℝ) < E) :
    ∃ ε : ℝ, 0 < ε ∧
      ((1 + θ) * k + ε) ^ (u - 1) * ((u - 1).factorial : ℝ) < E ∧
      ∀ δ : ℝ, 0 < δ → δ < ε →
        ((1 + θ) * k + δ) ^ (u - 1) * ((u - 1).factorial : ℝ) < E := by
  let S := {d : ℝ | ((1 + θ) * k + d) ^ (u - 1) * ((u - 1).factorial : ℝ) < E}
  have ho : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp ho 0 (by simpa [S] using hE)
  have h : ∀ d : ℝ, 0 < d → d < r → d ∈ S := by
    intro d hd hdr
    apply hs
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hd] using hdr
  exact ⟨r/2, by linarith, h _ (by linarith) (by linarith), fun d hd hδ => h d hd (by linarith)⟩
end Q484.Quant
