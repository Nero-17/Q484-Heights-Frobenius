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
      ∀ r : R, θ (algebraMap (R ⧸ C) (Localization.Away (Ideal.Quotient.mk C t)) (Ideal.Quotient.mk C r)) =
        Ideal.Quotient.mk D (algebraMap R S r) := by
  have hm : C.map (algebraMap R S) = D := by
    rw [h]
    exact IsLocalization.map_under (Submonoid.powers t) S D
  refine ⟨hm,?_⟩
  clear h
  subst D
  let J := C.map (algebraMap R S)
  have loc : IsLocalization ((Submonoid.powers t).map (Ideal.Quotient.mk C)) (S ⧸ J) := by
    exact IsLocalization.of_surjective (Submonoid.powers t) S
      (Ideal.Quotient.mk C) Ideal.Quotient.mk_surjective (Ideal.Quotient.mk J)
      Ideal.Quotient.mk_surjective rfl (by simp only [Ideal.mk_ker, J, le_refl])
  rw [Submonoid.map_powers] at loc
  letI : IsLocalization (Submonoid.powers (Ideal.Quotient.mk C t)) (S ⧸ J) := loc
  let e := IsLocalization.algEquiv (Submonoid.powers (Ideal.Quotient.mk C t))
    (Localization.Away (Ideal.Quotient.mk C t)) (S ⧸ J)
  exact ⟨e.toRingEquiv,fun r => e.commutes (Ideal.Quotient.mk C r)⟩

private theorem fullDvrAway7 {F O : Type} [Field F] [CommRing O] [IsDomain O]
    [Algebra O F] [IsDiscreteValuationRing O] (π : O) (hirr : Irreducible π)
    (inj : Function.Injective (algebraMap O F))
    (cover : ∀ x : F, (∃ a : O, algebraMap O F a = x) ∨
      (∃ b : O, algebraMap O F b = x⁻¹)) : IsLocalization.Away π F := by
  apply IsLocalization.Away.mk (S := F) π
  · apply isUnit_iff_ne_zero.mpr
    exact fun h => hirr.ne_zero (inj (h.trans (map_zero (algebraMap O F)).symm))
  · intro x
    rcases cover x with ⟨a,ha⟩ | ⟨b,hb⟩
    · exact ⟨0,a,by rw [pow_zero,mul_one,ha]⟩
    by_cases hz : x = 0
    · exact ⟨0,0,by simp [hz]⟩
    have hn : b ≠ 0 := fun h => inv_ne_zero hz (hb.symm.trans (by rw [h,map_zero]))
    obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hn hirr
    refine ⟨n,u.val,?_⟩
    rw [← map_pow, ← hu, map_mul, hb, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  · intro a b h
    exact ⟨0,by rw [inj h]⟩

private theorem polyAway7 {O F I : Type} [CommRing O] [CommRing F] [Algebra O F]
    (π : O) [IsLocalization.Away π F] (C : Ideal (MvPolynomial I O))
    (D : Ideal (MvPolynomial I F))
    (h : C = D.comap (MvPolynomial.map (algebraMap O F))) :
    let up := MvPolynomial.map (σ := I) (algebraMap O F)
    let c := (Ideal.Quotient.mk C).comp MvPolynomial.C
    let z := fun k => Ideal.Quotient.mk C (MvPolynomial.X k)
    let m := algebraMap (MvPolynomial I O ⧸ C) (Localization.Away (c π))
    C.map up = D ∧
    ∃ θ : Localization.Away (c π) ≃+* (MvPolynomial I F ⧸ D),
      (∀ q, θ (m (Ideal.Quotient.mk C q)) = Ideal.Quotient.mk D (up q)) ∧
      (∀ a : O, θ (m (c a)) = Ideal.Quotient.mk D (MvPolynomial.C (algebraMap O F a))) ∧
      ∀ k, θ (m (z k)) = Ideal.Quotient.mk D (MvPolynomial.X k) := by
  intro up c z m
  letI : Algebra (MvPolynomial I O) (MvPolynomial I F) :=
    MvPolynomial.algebraMvPolynomial (R := O) (S := F) (σ := I)
  have loc := MvPolynomial.isLocalization (σ := I) (Submonoid.powers π) F
  rw [Submonoid.map_powers] at loc
  letI : IsLocalization.Away (MvPolynomial.C (σ := I) π) (MvPolynomial I F) := loc
  obtain ⟨hm,θ,hθ⟩ := fullQuotientAway7 (R := MvPolynomial I O) (S := MvPolynomial I F)
    (MvPolynomial.C π) C D h
  have eq (q : MvPolynomial I O) :
      θ (m (Ideal.Quotient.mk C q)) = Ideal.Quotient.mk D (up q) := hθ q
  refine ⟨hm,θ,eq,?_,?_⟩
  · intro a
    exact (eq (MvPolynomial.C a)).trans (congrArg (Ideal.Quotient.mk D)
      (MvPolynomial.map_C (σ := I) (algebraMap O F) a))
  · intro k
    exact (eq (MvPolynomial.X k)).trans (congrArg (Ideal.Quotient.mk D)
      (MvPolynomial.map_X (algebraMap O F) k))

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
  letI : IsLocalization.Away π M := fullDvrAway7 (O := ↥O) (F := ↥M) π hirr
    (fun _ _ h => Subtype.ext h) (by
      intro x
      by_cases hx : ‖x‖ ≤ 1
      · exact Or.inl ⟨⟨x,hx⟩,rfl⟩
      · have hInv : ‖x⁻¹‖ ≤ 1 := by
          rw [norm_inv]
          exact inv_le_one_of_one_le₀ (le_of_not_ge hx)
        exact Or.inr ⟨⟨x⁻¹,hInv⟩,rfl⟩)
  have h : C = D.comap up := by
    ext q
    rw [Ideal.mem_comap]
    unfold C D n7FullChartKernel
    simp only [Ideal.mem_iInf,RingHom.mem_ker]
    refine forall_congr' fun v => ?_
    have eval : n7_chart_map (algebraMap M L) v.val (up q) =
        n7_chart_map coeffMap v.val q :=
      MvPolynomial.eval₂Hom_map_hom (algebraMap O M) v.val (algebraMap M L) q
    rw [eval]
  exact polyAway7 (O := O) (F := M) (I := I) π C D h

#print axioms n7FullCoefficientExtension
end
end Q484.PackSeven
