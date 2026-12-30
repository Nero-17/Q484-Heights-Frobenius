import Q484.HeightFull.VectorArchInput
import Q484.HeightFull.MarkedArchExpProject
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Main Q484.Height
open scoped CategoryTheory.MonObj Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
theorem n22SharedArchReadout :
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
    ∀ [Algebra K ℂ] (g₂ : K) (data : MarkedArchClassical E e t (c k) g₂)
      (z w : ℂ), data.projC z ≠ 0 →
      ∃ hy : (E.project _ (data.expV (z,w))).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2,
        ambientEval V (data.expV (z,w)).toMul hy b₀ = w - data.ζ z := by
  intro K _ _ A E e _ t ht c k hc readout
  obtain ⟨b₀, alg, _⟩ := readout
  refine ⟨b₀, alg, ?_⟩
  intro _ g₂ data z w hn
  obtain ⟨hy, _⟩ := data.chart z hn
  have hp := markedArchExpProject E e t ht (c k) g₂ data z w
  have hm : (E.project _ (data.expV (z,w))).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2 := by
    rw [hp]
    exact hy
  refine ⟨hm, ?_⟩
  have hs : ∀ y : A.pointsOver ℂ, y = data.projC z →
      ∀ h : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2,
      sectionValueAt E e t 2 y h = vectorLocalAtZero E e t (data.projC z) := by
    intro y he h
    subst y
    rw [vectorLocalAtZero_ne E e t _ hn, vectorLocalValue, dif_pos hy]
  have ha := (alg ℂ (data.expV (z,w)) hm).2
  rw [hs _ hp hm] at ha
  have hb := data.ch z (w - data.ζ z) hn
  rw [sub_add_cancel] at hb
  have heq := add_left_cancel (ha.symm.trans hb)
  apply mul_left_cancel₀ (show algebraMap K ℂ (c k) ≠ 0 from fun h => hc ((algebraMap K ℂ).injective (h.trans (map_zero _).symm)))
  exact congrFun (ambientKernel_injective E heq) k
end Q484.HeightFull
