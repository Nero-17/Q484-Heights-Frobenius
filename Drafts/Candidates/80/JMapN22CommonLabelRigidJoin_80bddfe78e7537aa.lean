import JMapN22CommonLabelArchLift
import JMapN22RigidIntegralReadout
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local Q484.AddChange Q484.HeightFull Q484.Main Q484.Height
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
theorem Q484.HeightFull.n22CommonLabelRigidJoin :
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.HeightFull Q484.Main Q484.Height in
open scoped CategoryTheory.MonObj Classical in
∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K)
  (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
  (t : ∀ i, standardObject A e i ⟶ E.total)
  (_ : ∀ i, t i ≫ E.projection = standardMap A e i)
  (c : Fin E.degree → K) (k : Fin E.degree) (_ : c k ≠ 0)
  (_ : VectorArchReadout e E t c k),
  let V := E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K 2)
  ∃ b₀ : Γ(E.total.left,V), ∃ f : Fin 3 → Γ(E.total.left,V), f 2 = b₀ ∧
    ((e ≫ projection (Fin 3) K = A.variety.hom) →
    ∀ (A₀ : Fin 5 → K), Q484.HeightFull.VectorAffineModel e A₀ → ∀ (W : WeierstrassCurve K),
  ∃ B r : ℕ, 0 < B ∧
  ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
    [(W.baseChange F).IsElliptic]
    (u : A.pointsOver F ≃+ (W.baseChange F).toAffine.Point) (_ : VectorCubicRep e u)
    (N : ℕ) (_ : 0 < N) (Y : E.ambientPoints F) (_ : N • Y = 0) (_ : Y ≠ 0),
    let y := E.project (Over.mk (fieldSpecMap K F)) Y
    ∃ hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2,
      (∀ j : Fin 3, IsIntegral ℤ (((B * N^r : ℕ) : F) * ambientEval V Y.toMul (hy) (f j))) ∧
      ∀ (M L κ : Type) [Field M] [Field L] [Field κ] [Algebra K M] [Algebra K L]
        [CharZero L] [DecidableEq L] [DecidableEq κ]
        (j : F →ₐ[K] M) (φ : M →ₐ[K] L)
        (W : WeierstrassCurve L) (D : WeierstrassCurve κ)
        (u : A.pointsOver L ≃+ W.toAffine.Point)
        (r : W.toAffine.Point → D.toAffine.Point)
        (a : killedBy N W.toAffine.Point ≃+ killedBy N D.toAffine.Point)
        (_ : ∀ P, (a P).val = r P.val)
        (Z : E.ambientPoints L) (_ : N • Z = 0)
        (_ : r (u (E.project _ Z)) = r (u (E.project _ (changePoint E (φ.comp j) Y)))),
        ∃ T : E.ambientPoints M, T = changePoint E j Y ∧ changePoint E φ T = Z ∧
          (∀ T' : E.ambientPoints M, changePoint E φ T' = Z → T' = T) ∧
          (∃ hT : (E.project _ T).toMul.left (⊥ : PrimeSpectrum M) ∈ e ⁻¹ᵁ U K 2,
          (∀ i : Fin 3, j (ambientEval V Y.toMul hy (f i)) = ambientEval V T.toMul hT (f i)) ∧
          ∀ d a₁ : M,
            (j (ambientEval V Y.toMul hy (f 2)) = d + a₁ / 2 ↔
              T = sectionValueAt E e t 2 (E.project _ T) hT +
                E.ambientKernel M (fun j => algebraMap K M (c j) * (d + a₁ / 2)))) ∧
          ∀ [Algebra K ℂ] (τ : M →ₐ[K] ℂ) (g₂ : K) (data : MarkedArchClassical E e t (c k) g₂),
            ∃ z w : ℂ, data.expV (z,w) = changePoint E τ T ∧
              changePoint E (τ.comp j) Y = data.expV (z,w) ∧ data.projC z ≠ 0 ∧
              (τ.comp j) (ambientEval V Y.toMul hy (f 0)) = data.X z ∧
              (τ.comp j) (ambientEval V Y.toMul hy (f 1)) = data.Y z ∧
              (τ.comp j) (ambientEval V Y.toMul hy (f 2)) = w - data.ζ z) := open scoped CategoryTheory.MonObj Classical in by
  intro K _ _ A E e _ t ht c k hk readout V
  obtain ⟨b₀, _, cont⟩ := n22RigidIntegralReadout K A E e t ht c k hk readout
  obtain ⟨f, hf, hcoord⟩ := n22CommonLabelArchLift K A E e t ht b₀
  refine ⟨b₀, f, hf, ?_⟩
  intro he A₀ model W
  obtain ⟨B, r, hB, integral⟩ := cont f hf he A₀ model W
  refine ⟨B, r, hB, ?_⟩
  intro F _ _ _ _ _ u rep N hN Y hNY hY y
  obtain ⟨hy, hi, harch, hbase⟩ := integral F u rep N hN Y hNY hY
  refine ⟨hy, hi, ?_⟩
  intro M L κ _ _ _ _ _ _ _ _ j φ W' D u' r' a ha Z hZ hlabel
  letI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨T, hT, hφ, uniq, lift⟩ :=
    (hcoord F Y hy).2.2 M L κ j φ N W' D u' r' a ha Z hNY hY hZ hlabel
  refine ⟨T, hT, hφ, uniq, ?_, ?_⟩
  · subst T
    exact hbase M j
  · intro _ τ g₂ data
    obtain ⟨z, w, hw, heq, hp, hx, hyval⟩ := lift τ (c k) g₂ data
    exact ⟨z, w, hw, heq, hp, hx, hyval, harch (τ.comp j) g₂ data z w hp heq⟩
