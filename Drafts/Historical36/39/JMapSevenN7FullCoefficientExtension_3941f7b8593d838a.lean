import JMapSevenN7FullChartContractionRadius
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Ideal

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
open Q484.Main Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8192

private theorem fullQuotientAway7 {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (t : R) [IsLocalization.Away t S] (C : Ideal R) (D : Ideal S)
    (h : C = D.comap (algebraMap R S)) :
    C.map (algebraMap R S) = D ∧
    ∃ θ : Localization.Away (Ideal.Quotient.mk C t) ≃+* (S ⧸ D),
      ∀ r : R, θ (algebraMap (R ⧸ C) _ (Ideal.Quotient.mk C r)) =
        Ideal.Quotient.mk D (algebraMap R S r) := by
  subst C
  let J := D.comap (algebraMap R S)
  have hm : J.map (algebraMap R S) = D :=
    IsLocalization.map_under (Submonoid.powers t) S D
  have loc : IsLocalization ((Submonoid.powers t).map (Ideal.Quotient.mk J)) (S ⧸ D) := by
    apply IsLocalization.of_surjective (Submonoid.powers t) S
      (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective (Ideal.Quotient.mk D)
      Ideal.Quotient.mk_surjective rfl
    simpa only [Ideal.mk_ker] using hm.symm.le
  rw [Submonoid.map_powers] at loc
  letI : IsLocalization (Submonoid.powers (Ideal.Quotient.mk J t)) (S ⧸ D) := loc
  let e := IsLocalization.algEquiv (Submonoid.powers (Ideal.Quotient.mk J t))
    (Localization.Away (Ideal.Quotient.mk J t)) (S ⧸ D)
  exact ⟨hm,e.toRingEquiv,fun r => e.commutes (Ideal.Quotient.mk J r)⟩

private theorem fullDvrAway7 {F : Type} [Field F] (O : Subring F)
    [IsDiscreteValuationRing O] (π : O) (hirr : Irreducible π)
    (cover : ∀ x : F, x ∈ O ∨ x⁻¹ ∈ O) : IsLocalization.Away π F := by
  have inj : Function.Injective (algebraMap O F) := fun _ _ h => Subtype.ext h
  apply IsLocalization.Away.mk
  · exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ inj).mpr hirr.ne_zero)
  · intro x
    rcases cover x with hx | hx
    · refine ⟨0,⟨x,hx⟩,?_⟩
      change x * _ ^ (0 : ℕ) = x
      rw [pow_zero,mul_one]
    by_cases hz : x = 0
    · exact ⟨0,0,by simp [hz]⟩
    let b : O := ⟨x⁻¹,hx⟩
    have hb : b ≠ 0 := fun h => inv_ne_zero hz (congrArg Subtype.val h)
    obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb hirr
    refine ⟨n,u.val,?_⟩
    rw [← map_pow, ← hu, map_mul, ← mul_assoc]
    change x * x⁻¹ * _ = _
    rw [mul_inv_cancel₀ hz, one_mul]
  · intro a b h
    exact ⟨0,by rw [inj h]⟩

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]

theorem n7FullCoefficientExtension {K : Type} [Field K] [Algebra K L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    [Algebra K M] [IsScalarTower K M L] (π : n7_integer_ring M) (hirr : Irreducible π)
    (A : AbelianVariety K) {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (_hproj : f ≫ projection I K = A.variety.hom) (j : I) :
    let O := n7_integer_ring M
    let coeffMap := (valuationSubring p L).subtype.comp (n7_integer_map M)
    let T := {v : I → L | ∃ (Q : A.pointsOver L)
      (h : inChart (Q.toMul.left ≫ f) j),
      ∀ k, v k = affineCoord (Q.toMul.left ≫ f) j h k}
    let C := n7FullChartKernel coeffMap T
    let D := n7FullChartKernel (algebraMap M L) T
    let R := MvPolynomial I O ⧸ C
    let c := (Ideal.Quotient.mk C).comp MvPolynomial.C
    let z := fun k => Ideal.Quotient.mk C (MvPolynomial.X k)
    let m := algebraMap R (Localization.Away (c π))
    let up := MvPolynomial.map (σ := I) (algebraMap O M)
    C.map up = D ∧
    ∃ θ : Localization.Away (c π) ≃+* (MvPolynomial I M ⧸ D),
      (∀ q, θ (m (Ideal.Quotient.mk C q)) = Ideal.Quotient.mk D (up q)) ∧
      (∀ a : O, θ (m (c a)) = Ideal.Quotient.mk D (MvPolynomial.C (algebraMap O M a))) ∧
      ∀ k, θ (m (z k)) = Ideal.Quotient.mk D (MvPolynomial.X k) := by
  intro O coeffMap T C D R c z m up
  letI : IsDiscreteValuationRing O := n7_integer_dvr M
  letI : IsLocalization.Away π M := fullDvrAway7 O π hirr (by
    intro x
    by_cases hx : ‖x‖ ≤ 1
    · exact Or.inl hx
    · right
      change ‖x⁻¹‖ ≤ 1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (le_of_not_ge hx))
  have loc := MvPolynomial.isLocalization (σ := I) (Submonoid.powers π) M
  rw [Submonoid.map_powers] at loc
  letI : IsLocalization.Away (MvPolynomial.C (σ := I) π) (MvPolynomial I M) := loc
  have eval (v : T) :
      (n7_chart_map (algebraMap M L) v.val).comp up = n7_chart_map coeffMap v.val := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,up,MvPolynomial.map_C]
      change n7_chart_map (algebraMap M L) v.val (MvPolynomial.C (algebraMap O M a)) =
        n7_chart_map ((algebraMap M L).comp (algebraMap O M)) v.val (MvPolynomial.C a)
      simp [n7_chart_map]
    · intro k
      simp [n7_chart_map,up]
  have h : C = D.comap up := by
    ext q
    rw [Ideal.mem_comap]
    unfold C D n7FullChartKernel
    simp only [Ideal.mem_iInf,RingHom.mem_ker]
    exact forall_congr' fun v => by rw [← RingHom.comp_apply,eval v]
  obtain ⟨hm,θ,hθ⟩ := fullQuotientAway7 (S := MvPolynomial I M)
    (MvPolynomial.C π) C D h
  refine ⟨hm,θ,hθ,?_,?_⟩
  · intro a
    simpa only [MvPolynomial.algebraMap_def,MvPolynomial.map_C] using hθ (MvPolynomial.C a)
  · intro k
    simpa only [MvPolynomial.algebraMap_def,MvPolynomial.map_X] using hθ (MvPolynomial.X k)

#print axioms n7FullCoefficientExtension
end
end Q484.PackSeven
