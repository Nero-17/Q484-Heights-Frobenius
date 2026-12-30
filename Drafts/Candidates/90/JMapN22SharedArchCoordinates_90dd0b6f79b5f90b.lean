import Q484.HeightFull.MarkedArchExpProject
import Q484.AddChange.Pivot
import Q484.Geometry.PullChart
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.HeightFull Q484.Main Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
theorem Q484.HeightFull.n22SharedArchCoordinates :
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
      ∀ [Algebra K ℂ] (σ : F →ₐ[K] ℂ) (c g₂ : K) (data : MarkedArchClassical E e t c g₂)
        (z w : ℂ), data.projC z ≠ 0 → changePoint E σ Y = data.expV (z,w) →
        σ (ambientEval V Y.toMul hy (f 0)) = data.X z ∧
        σ (ambientEval V Y.toMul hy (f 1)) = data.Y z := by
  intro K _ _ A E e _ t ht V b₀
  let a : Fin 3 → Γ(E.total.left,V) := fun i =>
    E.projection.left.app (e ⁻¹ᵁ U K 2) (e.app (U K 2) (sectionEquiv K 2 (ratio K 2 i)))
  refine ⟨![a 0, 2 * a 1, b₀], rfl, ?_⟩
  intro F _ _ Y hy
  have ha (i : Fin 3) : ambientEval V Y.toMul hy (a i) =
      pivotRatios e 2 (E.project _ Y) hy i := by rfl
  have hb : ambientEval V Y.toMul hy (2 * a 1) =
      2 * pivotRatios e 2 (E.project _ Y) hy 1 := by
    rw [map_mul, map_ofNat, ha]
  refine ⟨ha 0, hb, ?_⟩
  intro _ σ c g₂ data z w hz he
  obtain ⟨hm, hc⟩ := data.chart z hz
  have hp : Additive.ofMul (changeArrow σ ≫ (E.project _ Y).toMul) = data.projC z := by
    change E.project _ (changePoint E σ Y) = data.projC z
    rw [he]
    exact markedArchExpProject E e t ht c g₂ data z w
  have hratio (y : A.pointsOver ℂ) (h : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
      (h' : y = data.projC z) : pivotRatios e 2 y h = ![data.X z, data.Y z / 2, 1] := by
    subst y
    exact hc
  have hσ (i : Fin 3) : σ (pivotRatios e 2 (E.project _ Y) hy i) =
      (![data.X z, data.Y z / 2, 1] : Fin 3 → ℂ) i := by
    have hm' := (change_mem σ (e ⁻¹ᵁ U K 2) (E.project _ Y).toMul).mpr hy
    unfold pivotRatios
    rw [change_eval σ _ (E.project _ Y).toMul hy hm']
    exact congrFun (hratio _ hm' hp) i
  change σ (ambientEval V Y.toMul hy (a 0)) = data.X z ∧
    σ (ambientEval V Y.toMul hy (2 * a 1)) = data.Y z
  rw [ha, hb, map_mul, map_ofNat, hσ, hσ]
  exact ⟨rfl, show (2 : ℂ) * (data.Y z / 2) = data.Y z by ring⟩
