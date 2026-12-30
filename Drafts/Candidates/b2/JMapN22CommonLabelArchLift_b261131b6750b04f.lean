import JMapN22CommonPointDescent
import JMapN22ResidueLabelLiftIdentity
import JMapN22SharedArchCoordinates
import Q484.HeightFull.ChosenTowerKernel
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.HeightFull Q484.Main Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
theorem Q484.HeightFull.n22CommonLabelArchLift :
∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K)
  (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
  (t : ∀ i, standardObject A e i ⟶ E.total)
  (_ : ∀ i, t i ≫ E.projection = standardMap A e i),
  let V := E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K 2)
  ∀ b₀ : Γ(E.total.left,V),
  ∃ f : Fin 3 → Γ(E.total.left,V), f 2 = b₀ ∧
    ∀ (F : Type) [Field F] [Algebra K F] (Y : E.ambientPoints F)
      (hy : (E.project _ Y).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2),
      ambientEval V Y.toMul hy (f 0) = pivotRatios e 2 (E.project _ Y) hy 0 ∧
      ambientEval V Y.toMul hy (f 1) = 2 * pivotRatios e 2 (E.project _ Y) hy 1 ∧
      ∀ (M L k : Type) [Field M] [Field L] [Field k] [Algebra K M] [Algebra K L]
        [CharZero L] [DecidableEq L] [DecidableEq k]
        (j : F →ₐ[K] M) (φ : M →ₐ[K] L) (N : ℕ) [NeZero N]
        (W : WeierstrassCurve L) (D : WeierstrassCurve k)
        (u : A.pointsOver L ≃+ W.toAffine.Point)
        (r : W.toAffine.Point → D.toAffine.Point)
        (a : killedBy N W.toAffine.Point ≃+ killedBy N D.toAffine.Point)
        (_ : ∀ P, (a P).val = r P.val)
        (Z : E.ambientPoints L) (_ : N • Y = 0) (_ : Y ≠ 0) (_ : N • Z = 0)
        (_ : r (u (E.project _ Z)) = r (u (E.project _ (changePoint E (φ.comp j) Y)))),
        ∃ T : E.ambientPoints M, T = changePoint E j Y ∧ changePoint E φ T = Z ∧
          (∀ T' : E.ambientPoints M, changePoint E φ T' = Z → T' = T) ∧
          ∀ [Algebra K ℂ] (τ : M →ₐ[K] ℂ) (c g₂ : K) (data : MarkedArchClassical E e t c g₂),
            ∃ z w : ℂ, data.expV (z,w) = changePoint E τ T ∧
              changePoint E (τ.comp j) Y = data.expV (z,w) ∧ data.projC z ≠ 0 ∧
              (τ.comp j) (ambientEval V Y.toMul hy (f 0)) = data.X z ∧
              (τ.comp j) (ambientEval V Y.toMul hy (f 1)) = data.Y z := by
  intro K _ _ A E e _ t ht
  dsimp only
  intro b₀
  obtain ⟨f, hf, hcoord⟩ := n22SharedArchCoordinates K A E e t ht b₀
  refine ⟨f, hf, ?_⟩
  intro F _ _ Y hy
  obtain ⟨hx, hyval, harch⟩ := hcoord F Y hy
  refine ⟨hx, hyval, ?_⟩
  intro M L k _ _ _ _ _ _ _ _ j φ N _ W D u r a ha Z hY hn hZ hlabel
  have hz := (n22ResidueLabelLiftIdentity K F L k A E (φ.comp j) N
    (NeZero.pos N) W D u r a ha Y Z hY hZ).mp hlabel
  refine ⟨changePoint E j Y, rfl, ?_, ?_, ?_⟩
  · exact ((n22CommonPointDescent K F M L L A E j φ φ Y
      (changePoint E j Y)).1.mpr rfl).trans hz.symm
  · intro T hT
    exact (n22CommonPointDescent K F M L L A E j φ φ Y T).1.mp (hT.trans hz)
  · intro _ τ c g₂ data
    obtain ⟨⟨z,w⟩, hw⟩ := data.lift (changePoint E τ (changePoint E j Y))
    have he := hw.trans ((n22CommonPointDescent K F M L ℂ A E j φ τ Y
      (changePoint E j Y)).2.mpr rfl)
    have hv : (⟨Y,hY⟩ : killedBy N (E.ambientPoints F)) ≠ 0 := by
      intro h
      exact hn (congrArg Subtype.val h)
    have hp := chosenTowerNonzero E e t c g₂ data (τ.comp j) ⟨Y,hY⟩ hv z w he
    exact ⟨z,w,hw,he.symm,hp,harch (τ.comp j) c g₂ data z w hp he.symm⟩
