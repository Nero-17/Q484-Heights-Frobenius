import Q484.QuantFull.MixedSourceCenter
namespace Q484.QuantTheta
open CategoryTheory AlgebraicGeometry Q484.ChartPhysical Q484.Mixed Q484.Readout Q484.Main Q484.Geometry Q484.ReceivingFull Q484.QuantTheta
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false

theorem n7MixedSourceUniformCenter : (open CategoryTheory AlgebraicGeometry Q484.ChartPhysical Q484.Mixed Q484.Readout Q484.Main Q484.Geometry Q484.ReceivingFull Q484.QuantTheta in
open scoped CategoryTheory.MonObj Classical in
∀ {K F L : Type} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
    [Algebra F L] [IsScalarTower K F L] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {n dim l N : ℕ} [NeZero N] {T : Type} [Fintype T] [DecidableEq T]
    (e : Fin dim ≃ Fin n ⊕ T)
    (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (exp : V →+ fieldRows E.total ℂ) (basis : (Fin n → ℂ) ≃ₗ[ℂ] V)
    (σ : L →ₐ[K] ℂ) (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hlab : ∀ w, vectorEmbedding E T (restrictPoints E.total (embeddingArrow σ))
      σ.toRingHom (vectorTower E T F L (label w)) =
      periodValue (complexProductExp (exp.comp basis.toLinearMap.toAddMonoidHom)) N w)
    (Q : vectorPoints E T F) (U : V)
    (hQ : restrictPoints E.total (embeddingArrow σ) (vectorTower E T F L Q).1 = exp ((N:ℂ)⁻¹ • U))
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
    (hf : ∀ g : F ≃ₐ[K] F, vectorAct E T g (N • Q) = N • Q)
    (t : V ≃ₗ[ℂ] (Fin n → ℂ)),
    let D₀ : ℝ := ‖(basis.trans t).toLinearMap.toContinuousLinearMap‖ + ‖t U‖
    ∀ (g : F ≃ₐ[K] F) (τ : F →ₐ[K] ℂ), (∀ x, τ x = σ (algebraMap F L (g x))) →
    ∀ (y : FullGrid (Fin n ⊕ T) N) (j : Option (Fin dim)),
      ∃ w : Fin n → ℂ, ‖w‖ ≤ D₀ ∧ exp (t.symm w) =
        restrictPoints E.total (embeddingArrow τ) (gridBlock Q label y (j.map e)).1) := by
  intro K F L _ _ _ _ _ _ _ _ A E V _ _ n dim l N _ T _ _ e ιe exp basis σ label hlab Q U hQ hi ho hf t D₀ g τ hτ y j
  letI := vectorAction E T F
  let p := fullGridEquiv _ N (fullGridPerm label hi ho Q hf g y) ∘ ιe
  let c := fun i => (Q484.FourierCut.gridPoint p i : ℂ)
  have hc (i : Fin l) : ‖c i‖ ≤ 1 := by
    have h := Q484.FourierCut.gridPoint_mem p i
    unfold c
    rw [Complex.norm_real, Real.norm_of_nonneg h.1]
    exact h.2.le
  let b := c ∘ mixedBlock e (mixedDirectionIndex e ιe) j
  let m := if j = none then c ((mixedDirectionIndex e ιe).symm (.inl ())) • U else 0
  refine ⟨t (basis b + m), ?_, ?_⟩
  · have hb : ‖b‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => hc _)
    have hm : ‖t m‖ ≤ ‖t U‖ := by
      dsimp only [m]
      split
      · rw [map_smul, norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hc _)
      · rw [map_zero, norm_zero]
        exact norm_nonneg _
    rw [map_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ hm)
    let B := (basis.trans t).toLinearMap.toContinuousLinearMap
    exact (B.le_opNorm b).trans (mul_le_of_le_one_right (norm_nonneg _) hb)
  · rw [LinearEquiv.symm_apply_apply]
    exact (mixedSourceCenter (E := E) e ιe exp basis σ label hlab Q U hQ hi ho hf g τ hτ y).2 j

end Q484.QuantTheta
