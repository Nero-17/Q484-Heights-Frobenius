import Q484.PositiveSection.Affine
open Filter Q484.PositiveSection
open scoped Topology

theorem Q484.PositiveSection.atlasN6CutoffGerm {K B I : Type} [Field K] [Algebra K ℂ] [CommRing B] [Algebra K B] [Fintype I]
    (coord : I → B) (k : ℕ) (p : (Fin k → ℂ) → B →ₐ[K] ℂ)
    (hp : ∀ u, AnalyticAt ℂ (fun z => p z u) 0)
    (eta : ℝ) (heta : 0 < eta) (hcenter : 4 * eta ≤ ‖frame coord (p 0)‖) :
    ∀ᶠ z in 𝓝 (0 : Fin k → ℂ), 3 * eta ≤ ‖frame coord (p z)‖ := by
  classical
  have hsum (s : Finset I) :
      ContinuousAt (fun z => ∑ i ∈ s, ‖p z (coord i)‖ ^ 2) 0 := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuousAt_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((hp (coord i)).continuousAt.norm.pow 2).add ih
  have hroot : ContinuousAt (fun z => Real.sqrt (1 + ∑ i, ‖p z (coord i)‖ ^ 2)) 0 :=
    (continuousAt_const.add (hsum Finset.univ)).sqrt
  have hn : Real.sqrt (1 + ∑ i, ‖p 0 (coord i)‖ ^ 2) ≠ 0 := by positivity
  have hframe : ContinuousAt (fun z => frame coord (p z)) 0 := by
    unfold frame
    exact Complex.continuous_ofReal.continuousAt.comp (hroot.inv₀ hn)
  have hlt : 3 * eta < ‖frame coord (p 0)‖ := by linarith
  exact (hframe.norm.eventually (Ioi_mem_nhds hlt)).mono fun _ h => le_of_lt h
