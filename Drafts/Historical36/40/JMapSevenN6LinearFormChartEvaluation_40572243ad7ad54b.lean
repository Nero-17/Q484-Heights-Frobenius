import JMapSevenN6ChartLocalLinearRatios
import Q484.Geometry.AffineEval
import Q484.Projection.ProjectiveChartConstants
import Q484.Projection.Divisor

open CategoryTheory AlgebraicGeometry MvPolynomial Q484.Geometry
namespace Q484.Projection
open ProjectiveChart
open scoped Classical
attribute [local instance] sectionAlgebra MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 5000000
variable {I K : Type} [Field K]

private theorem n6ChartScalar (Y : Over (Spec (.of K))) (e : Y.left ⟶ space I K)
    (he : e ≫ projection I K = Y.hom) (j : I) (a : K) :
    e.app (U K j) (chartEquiv K j (C a)) = algebraMap K Γ(Y.left,e ⁻¹ᵁ U K j) a := by
  have h : CommRingCat.ofHom ((chartEquiv K j).toRingHom.comp C) =
      (Scheme.ΓSpecIso (.of K)).inv ≫ (projection I K).appLE ⊤ (U K j) (by simp) := by
    apply Spec.map_injective
    rw [← chart_projection, ← Category.assoc]
    exact sectionAlgebra_fromSpec (A := Over.mk (projection I K)) (U K j) (affine_U K j)
  have hc := Scheme.Hom.appLE_comp_appLE e (projection I K) ⊤ (U K j)
    (e ⁻¹ᵁ U K j) (by simp) le_rfl
  simp only [he] at hc
  have eq : CommRingCat.ofHom ((chartEquiv K j).toRingHom.comp C) ≫ e.app (U K j) =
      (Scheme.ΓSpecIso (.of K)).inv ≫ Y.hom.appLE ⊤ (e ⁻¹ᵁ U K j) (by simp) := by
    rw [h, Category.assoc, Scheme.Hom.app_eq_appLE, hc]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) a

private theorem n6FormExpansion [Fintype I] (p : MvPolynomial I K) (hp : p.IsHomogeneous 1) :
    p = ∑ k, C (p.coeff (Finsupp.single k 1)) * X k := by
  ext m
  rw [MvPolynomial.coeff_sum]
  simp only [coeff_C_mul, coeff_X]
  by_cases h : ∃ j, m = Finsupp.single j 1
  · obtain ⟨j,rfl⟩ := h
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      have hne : Finsupp.single b (1 : ℕ) ≠ Finsupp.single j 1 :=
        fun e => hbj (Finsupp.single_left_injective one_ne_zero e)
      rw [if_neg hne, mul_zero]
    · simp
  · have hz : p.coeff m = 0 := by
      by_contra hh
      have hd : m.degree = 1 := by
        rw [Finsupp.degree_eq_weight_one]
        exact hp hh
      exact h ((Finsupp.sum_eq_one_iff m).mp hd)
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro b _
    rw [if_neg (show Finsupp.single b (1 : ℕ) ≠ m from fun eq => h ⟨b,eq.symm⟩), mul_zero]

theorem n6LinearFormChartEvaluation [Fintype I] (Y : Over (Spec (.of K)))
    (e : Y.left ⟶ space I K) (he : e ≫ projection I K = Y.hom)
    (p : MvPolynomial I K) (hp : p ∈ grading I K 1) :
    ∃ c : I → K, (∀ k, c k = p.coeff (Finsupp.single k 1)) ∧
      p = ∑ k, C (c k) * X k ∧ ∀ j : I,
      n6LocalRatio e (X j) p (degree_X K j) hp =
        ∑ k, algebraMap K Γ(Y.left,e ⁻¹ᵁ U K j) (c k) *
          e.app (U K j) (sectionEquiv K j (ratio K j k)) ∧
      Y.left.basicOpen (n6LocalRatio e (X j) p (degree_X K j) hp) =
        (e ⁻¹ᵁ U K j) ⊓ (e ⁻¹ᵁ Proj.basicOpen (grading I K) p) := by
  let c := fun k => p.coeff (Finsupp.single k 1)
  have form : p = ∑ k, C (c k) * X k := n6FormExpansion p hp
  refine ⟨c, fun _ => rfl, form, ?_⟩
  intro j
  rw [n6LocalRatio_specialize]
  constructor
  · rw [form]
    simp only [map_sum, map_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc : specialize K j (C (c k)) = C (c k) := by simp [specialize]
    have hx : chartEquiv K j (specialize K j (X k)) = sectionEquiv K j (ratio K j k) := by
      rw [← specializeLoc_ratio]
      change sectionEquiv K j (ProjectiveChart.homogenize K j
        (specializeLoc K j (forgetDegree K j (ratio K j k)))) = _
      rw [homogenize_specialize]
    rw [hc, hx, n6ChartScalar Y e he]
  · rw [← Scheme.preimage_basicOpen, ← basicOpen_specialize K j p
        (show p.IsHomogeneous 1 from hp), Proj.basicOpen_mul]
    <;> rfl

end Q484.Projection
