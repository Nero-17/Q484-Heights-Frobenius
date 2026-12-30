import JMapN22GlobalLongChartBound
import JMapN22DirectThreeIntegral

theorem Q484.HeightFull.n22GlobalLongThreeIntegral :
open NumberField CategoryTheory AlgebraicGeometry Q484.Main Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.HeightFull in
open scoped CategoryTheory.MonObj in
∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K)
  (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
  (_ : e ≫ projection (Fin 3) K = A.variety.hom)
  (V : E.total.left.Opens) (hV : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K 2) ≤ V)
  (f : Fin 3 → Γ(E.total.left,V)) (A₀ : Fin 5 → K)
  (_ : Q484.HeightFull.VectorAffineModel e A₀) (W : WeierstrassCurve K),
  ∃ B k : ℕ, 0 < B ∧
  ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
    [(W.baseChange F).IsElliptic]
    (u : A.pointsOver F ≃+ (W.baseChange F).toAffine.Point) (_ : VectorCubicRep e u)
    (N : ℕ) (_ : 0 < N) (Y : E.ambientPoints F) (_ : N • Y = 0) (_ : Y ≠ 0),
    let y := E.project (Over.mk (fieldSpecMap K F)) Y
    ∃ hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2,
      ∀ j : Fin 3, IsIntegral ℤ (((B * N^k : ℕ) : F) * ambientEval V Y.toMul (hV hy) (f j)) := by
  intro K _ _ A E e _ he V hV f A₀ hmodel W
  obtain ⟨D, hD, chart⟩ := Q484.HeightFull.n22GlobalLongChartBound K W
  obtain ⟨B, k, hB, integral⟩ :=
    Q484.HeightFull.n22DirectThreeIntegral K A E e he V hV f A₀ hmodel D hD
  refine ⟨B, k, hB, ?_⟩
  intro F _ _ _ _ _ u hrep N hN Y hNY hY
  obtain ⟨hy, hX, _⟩ := chart F A E e u hrep N hN Y hNY hY
  exact ⟨hy, integral F N hN Y hNY hy hX⟩
