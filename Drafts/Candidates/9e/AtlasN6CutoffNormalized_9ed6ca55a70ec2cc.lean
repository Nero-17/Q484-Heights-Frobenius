import Q484.PositiveSection.FW
import Q484.PositiveSection.Tensor
open Filter Q484.PositiveSection
open scoped TensorProduct Topology

theorem Q484.PositiveSection.atlasN6CutoffNormalized {K B I : Type} [Field K] [Algebra K ℂ] [CommRing B] [Algebra K B] [Fintype I]
    (coord : I → B) (f cut v : (B →ₐ[K] ℂ) → ℂ) (M : ℕ) (eta : ℝ)
    (s : B ⊗[K] ℂ) (hf : regularAnalytic f)
    (hcut : ∀ φ, 2 * eta ≤ ‖frame coord φ‖ → cut φ = 1)
    (halg : ∀ φ, chartEval φ s * frame coord φ ^ M =
      cut φ * f φ * frame coord φ ^ M - v φ)
    (k : ℕ) (p : (Fin k → ℂ) → B →ₐ[K] ℂ)
    (hp : ∀ u, AnalyticAt ℂ (fun z => p z u) 0)
    (heta : 0 < eta)
    (hnear : ∀ᶠ z in 𝓝 (0 : Fin k → ℂ), 3 * eta ≤ ‖frame coord (p z)‖) :
    AnalyticAt ℂ (fun z => v (p z) / frame coord (p z) ^ M) 0 := by
  obtain ⟨J,inst,b,c,he⟩ := tensor_expansion s
  have hs : AnalyticAt ℂ (fun z => chartEval (p z) s) 0 := by
    have hsum : AnalyticAt ℂ (fun z => ∑ j, c j * p z (b j)) 0 := by
      refine Finset.analyticAt_fun_sum _ fun j _ => ?_
      exact (show AnalyticAt ℂ (fun _ : Fin k → ℂ => c j) 0 from analyticAt_const).mul (hp (b j))
    exact hsum.congr (Eventually.of_forall fun z => (he (p z)).symm)
  apply ((hf k p hp).sub hs).congr
  filter_upwards [hnear] with z hz
  have hv := halg (p z)
  rw [hcut (p z) ((by linarith : 2 * eta ≤ 3 * eta).trans hz), one_mul] at hv
  change f (p z) - chartEval (p z) s = v (p z) / frame coord (p z) ^ M
  apply (eq_div_iff (pow_ne_zero M (frame_ne coord (p z)))).2
  rw [sub_mul, hv]
  ring
