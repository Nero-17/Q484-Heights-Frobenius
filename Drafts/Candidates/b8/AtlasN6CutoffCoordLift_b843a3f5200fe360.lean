import Q484.Arch.AnalyticLift
import Q484.Geometry.CoordProject
open CategoryTheory AlgebraicGeometry Filter Topology Q484.Geometry Q484.Readout Q484.TangentBase Q484.Spread Q484.Arch
open scoped CategoryTheory.MonObj NNReal
attribute [local instance] VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

theorem Q484.Arch.atlasN6CutoffCoordLift {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A} {n d g : ℕ}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (C : E.parameters (Fin d)) (good : E.goodParameters C)
    (D : A.parameters (Fin g)) (j : Fin g ↪ Fin d)
    (h : C.U ≤ E.projection.left ⁻¹ᵁ D.U)
    (hpull : ∀ i, C.coord (j i) = E.projection.left.appLE D.U C.U h (D.coord i)) :
    ∃ l : (Fin g → ℂ) → Fin n → ℂ, AnalyticAt ℂ l 0 ∧ l 0 = 0 ∧
      ∃ L : ℝ≥0, ∃ S ∈ 𝓝 (0 : Fin g → ℂ), LipschitzOnWith L l S ∧
        ∀ y ∈ S, A.trivialExtension.ambientCoord D
          (E.project (Over.mk (fieldSpecMap K ℂ)) (exp (t.symm (l y)))) = y := by
  classical
  let u : (Fin g → ℂ) → Fin d → ℂ := fun y k =>
    if hk : k ∈ Set.range j then y hk.choose else 0
  have hu : AnalyticAt ℂ u 0 := by
    apply Q484.Local.analyticAtFinPi
    intro k
    by_cases hk : k ∈ Set.range j
    · simp only [u, dite_eq_left hk]
      exact (ContinuousLinearMap.proj hk.choose : (Fin g → ℂ) →L[ℂ] ℂ).analyticAt _
    · simp only [u, dite_eq_right hk]
      exact analyticAt_const
  have hu0 : u 0 = 0 := by
    funext k
    simp [u]
  have huj (y : Fin g → ℂ) : u y ∘ j = y := by
    funext i
    have hj : j i ∈ Set.range j := ⟨i,rfl⟩
    have he : hj.choose = i := j.injective hj.choose_spec
    simp only [Function.comp_apply, u, dite_eq_left hj, he]
  let c := baseCoordinates ℂ C good
  obtain ⟨w,hw,hw0,hr,_,_⟩ := hexp.inverse C good c (fun _ => rfl)
  let T := (c.symm.trans t).toLinearMap.toContinuousLinearMap
  let l := fun y => T (w (u y))
  have hl : AnalyticAt ℂ l 0 := (T.analyticAt _).comp (hw.comp_of_eq hu hu0)
  have hl0 : l 0 = 0 := by rw [show l 0 = T (w (u 0)) from rfl, hu0, hw0, map_zero]
  have ht : Tendsto (fun y => w (u y)) (𝓝 0) (𝓝 0) := by
    have hc := (hw.comp_of_eq hu hu0).continuousAt.tendsto
    simpa only [Function.comp_apply, hu0, hw0] using hc
  let F : (Fin d → ℂ) →+ E.ambientPoints ℂ := exp.comp c.symm.toLinearMap.toAddMonoidHom
  have hf : Tendsto F (𝓝 0) (𝓝 0) := by
    have hc : Continuous F := hexp.continuous c
    simpa only [map_zero] using hc.continuousAt (x := 0) |>.tendsto
  have hs : ∀ᶠ y in 𝓝 (0 : Fin g → ℂ), A.trivialExtension.ambientCoord D
      (E.project (Over.mk (fieldSpecMap K ℂ)) (exp (t.symm (l y)))) = y := by
    have hu' : Tendsto u (𝓝 0) (𝓝 0) := by simpa only [hu0] using hu.continuousAt.tendsto
    filter_upwards [hu'.eventually hr, (hf.comp ht).eventually
      (E.ambientCoord_project (L := ℂ) C D j h hpull)] with y hy he
    change E.ambientCoord C (F (w (u y))) = u y at hy
    change E.ambientCoord C (F (w (u y))) ∘ j =
      A.trivialExtension.ambientCoord D (E.project (Over.mk (fieldSpecMap K ℂ)) (F (w (u y)))) at he
    change A.trivialExtension.ambientCoord D (E.project (Over.mk (fieldSpecMap K ℂ))
      (exp (t.symm (t (c.symm (w (u y))))))) = y
    rw [t.symm_apply_apply]
    exact he.symm.trans ((congrArg (fun v : Fin d → ℂ => v ∘ j) hy).trans (huj y))
  obtain ⟨L,V,hV,hLip⟩ := hl.hasStrictFDerivAt.exists_lipschitzOnWith
  exact ⟨l,hl,hl0,L,_,inter_mem hV hs,hLip.mono Set.inter_subset_left,fun _ hy => hy.2⟩
