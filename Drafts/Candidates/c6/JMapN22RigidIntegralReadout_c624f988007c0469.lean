import JMapN22GlobalLongThreeIntegral
import JMapN22SharedArchReadout

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.HeightFull Q484.AddSection Q484.AddGraph Q484.Local Q484.Main Q484.Height
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
theorem Q484.HeightFull.n22RigidIntegralReadout :
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.HeightFull Q484.Main Q484.Height in
open scoped CategoryTheory.MonObj Classical in
∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K)
  (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
  (t : ∀ i, standardObject A e i ⟶ E.total)
  (_ : ∀ i, t i ≫ E.projection = standardMap A e i)
  (c : Fin E.degree → K) (k : Fin E.degree) (_ : c k ≠ 0)
  (_ : VectorArchReadout e E t c k),
  let V := E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K 2)
  ∃ b₀ : Γ(E.total.left,V),
    (∀ (F : Type) [Field F] [Algebra K F] (x : E.ambientPoints F)
      (hy : (E.project _ x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2),
      ambientEval V x.toMul hy b₀ =
        vectorAt E x (sectionValueAt E e t 2 (E.project _ x) hy) k / algebraMap K F (c k) ∧
      x = sectionValueAt E e t 2 (E.project _ x) hy +
        E.ambientKernel F (fun j => algebraMap K F (c j) * ambientEval V x.toMul hy b₀)) ∧
    ∀ (f : Fin 3 → Γ(E.total.left,V)), f 2 = b₀ →
    (e ≫ projection (Fin 3) K = A.variety.hom) →
    ∀ (A₀ : Fin 5 → K), Q484.HeightFull.VectorAffineModel e A₀ → ∀ (W : WeierstrassCurve K),
  ∃ B r : ℕ, 0 < B ∧
  ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
    [(W.baseChange F).IsElliptic]
    (u : A.pointsOver F ≃+ (W.baseChange F).toAffine.Point) (_ : VectorCubicRep e u)
    (N : ℕ) (_ : 0 < N) (Y : E.ambientPoints F) (_ : N • Y = 0) (_ : Y ≠ 0),
    let y := E.project (Over.mk (fieldSpecMap K F)) Y
    ∃ hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2,
      (∀ j : Fin 3, IsIntegral ℤ (((B * N^r : ℕ) : F) * ambientEval V Y.toMul (hy) (f j))) ∧
      (∀ [Algebra K ℂ] (σ : F →ₐ[K] ℂ) (g₂ : K) (data : MarkedArchClassical E e t (c k) g₂)
        (z w : ℂ), data.projC z ≠ 0 → changePoint E σ Y = data.expV (z,w) →
        σ (ambientEval V Y.toMul hy (f 2)) = w - data.ζ z) ∧
      ∀ (L : Type) [Field L] [Algebra K L] (φ : F →ₐ[K] L),
        let T := changePoint E φ Y
        ∃ hT : (E.project _ T).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K 2,
          (∀ j : Fin 3, φ (ambientEval V Y.toMul hy (f j)) = ambientEval V T.toMul hT (f j)) ∧
          ∀ d a₁ : L,
            (φ (ambientEval V Y.toMul hy (f 2)) = d + a₁ / 2 ↔
              T = sectionValueAt E e t 2 (E.project _ T) hT +
                E.ambientKernel L (fun j => algebraMap K L (c j) * (d + a₁ / 2))) := open scoped CategoryTheory.MonObj Classical in by
  intro K _ _ A E e _ t ht c k hk readout V
  obtain ⟨b₀, alg, arch⟩ := Q484.HeightFull.n22SharedArchReadout K A E e t ht c k hk readout
  refine ⟨b₀, alg, ?_⟩
  intro f hf he A₀ model W
  obtain ⟨B, r, hB, integral⟩ :=
    Q484.HeightFull.n22GlobalLongThreeIntegral K A E e he V le_rfl f A₀ model W
  refine ⟨B, r, hB, ?_⟩
  intro F _ _ _ _ _ u rep N hN Y hNY hY y
  obtain ⟨hy, hi⟩ := integral F u rep N hN Y hNY hY
  refine ⟨hy, hi, ?_, ?_⟩
  · intro _ σ g₂ data z w hn heq
    obtain ⟨hz, hval⟩ := arch g₂ data z w hn
    rw [hf]
    have transport (Z : E.ambientPoints ℂ) (hZ : changePoint E σ Y = Z)
        (hm : Z.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V) :
        σ (ambientEval V Y.toMul hy b₀) = ambientEval V Z.toMul hm b₀ := by
      subst Z
      exact change_eval σ V Y.toMul hy hm b₀
    exact (transport _ heq hz).trans hval
  · intro L _ _ φ T
    have hT : T.toMul.left (⊥ : PrimeSpectrum L) ∈ V :=
      (change_mem φ V Y.toMul).mpr hy
    refine ⟨hT, fun j => change_eval φ V Y.toMul hy hT (f j), ?_⟩
    intro d a₁
    rw [hf, change_eval φ V Y.toMul hy hT b₀]
    have ha := (alg L T hT).2
    constructor
    · intro h
      rw [← h]
      exact ha
    · intro h
      letI : AddCommGroup (E.ambientPoints L) :=
        schemePointsGroup E.total (Over.mk (fieldSpecMap K L))
      have eq := congrFun (ambientKernel_injective (L := L) E (add_left_cancel (ha.symm.trans h))) k
      exact mul_left_cancel₀ (show algebraMap K L (c k) ≠ 0 from
        fun hn => hk ((algebraMap K L).injective (hn.trans (map_zero _).symm))) eq
