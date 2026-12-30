import JMapSevenN7GenericSchemeSquare
import JMapSevenN7TensorHyperplanePullback
import N7TensorBaseChangeOpen

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Projection.ProjectiveChart
open Q484.Main Q484.Geometry
open scoped CategoryTheory.MonObj TensorProduct
namespace Q484.PackSeven
noncomputable section
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

private theorem n7ChangeCorner {A B W V Z : Scheme.{0}} (e : A ≅ B)
    (r : B ⟶ W) (u : A ⟶ W) (v : B ⟶ Z) (q : W ⟶ V) (z : Z ⟶ V)
    (comm : e.hom ≫ r = u) (pb : IsPullback r v q z) :
    IsPullback u (e.hom ≫ v) q z := by
  subst u
  refine pb.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  all_goals simp

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]

theorem n7GenericHyperplaneBaseChange {K : Type} [Field K] [Algebra K L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    [Algebra K M] [IsScalarTower K M L] (π : n7_integer_ring M) (hirr : Irreducible π)
    (A : AbelianVariety K) {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hproj : f ≫ projection I K = A.variety.hom) (j i : I) :
    let O := n7_integer_ring M
    let V := f ⁻¹ᵁ U K j
    let d := fun k : I => f.app (U K j) (sectionEquiv K j (ratio K j k))
    let pts := {v : I → L | ∃ (Q : A.pointsOver L)
      (h : inChart (Q.toMul.left ≫ f) j),
      ∀ k, v k = affineCoord (Q.toMul.left ≫ f) j h k}
    let C := n7FullChartKernel ((valuationSubring p L).subtype.comp (n7_integer_map M)) pts
    let B := Γ(A.variety.left,V)
    let S := ↥M ⊗[K] B
    let y := fun k => (1 : M) ⊗ₜ[K] d k
    let hV : IsAffineOpen V := (affine_U K j).preimage f
    let p₁ := pullback.fst (fieldSpecMap K ↥M) A.variety.hom
    let p₂ := pullback.snd (fieldSpecMap K ↥M) A.variety.hom
    let W := p₂ ⁻¹ᵁ V
    let inc : B →ₐ[K] S := Algebra.TensorProduct.includeRight
    let mk := Ideal.Quotient.mk C
    let T := Localization.Away (mk (MvPolynomial.C π))
    let m := algebraMap (MvPolynomial I ↥O ⧸ C) T
    let H := JPGeoSatIdeal (mk (MvPolynomial.C π))
      (Ideal.span (Set.range (fun _ : Unit => mk (MvPolynomial.X i))))
    let H' := H.map m
    let D := Ideal.span ({d i} : Set B)
    let J := Ideal.span ({y i} : Set S)
    let u := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk H'))
    let r := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
    let z := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk D)) ≫ hV.isoSpec.inv
    ∃ (θ : T ≃+* S) (e : (T ⧸ H') ≃+* (S ⧸ J)) (chart : Spec (.of S) ≅ W.toScheme)
      (v : CommRingCat.of (B ⧸ D) ⟶ CommRingCat.of (S ⧸ J)),
      let β := n7GenericSpecIso θ ≪≫ chart
      let β₀ := n7GenericSpecIso e
      let arrow := β₀.hom ≫ Spec.map v
      (∀ b, θ (m (mk b)) = MvPolynomial.aeval (R := ↥M) y
        (MvPolynomial.map (algebraMap ↥O ↥M) b)) ∧
      (∀ k, θ (m (mk (MvPolynomial.X k))) = y k) ∧
      H'.map θ.toRingHom = J ∧
      (∀ x, e (Ideal.Quotient.mk H' x) = Ideal.Quotient.mk J (θ x)) ∧
      chart.hom ≫ W.ι ≫ p₁ = Spec.map (CommRingCat.ofHom (algebraMap ↥M S)) ∧
      chart.hom ≫ W.ι ≫ p₂ = Spec.map (CommRingCat.ofHom inc.toRingHom) ≫ hV.fromSpec ∧
      chart.hom ≫ (p₂ ∣_ V) = Spec.map (CommRingCat.ofHom inc.toRingHom) ≫ hV.isoSpec.inv ∧
      β.hom ≫ W.ι ≫ p₁ =
        Spec.map (CommRingCat.ofHom (θ.symm.toRingHom.comp (algebraMap ↥M S))) ∧
      β.hom ≫ W.ι ≫ p₂ =
        Spec.map (CommRingCat.ofHom (θ.symm.toRingHom.comp inc.toRingHom)) ≫ hV.fromSpec ∧
      IsClosedImmersion u ∧ IsClosedImmersion (u ≫ β.hom) ∧ IsClosedImmersion z ∧
      β₀.hom ≫ r ≫ chart.hom = u ≫ β.hom ∧
      (u ≫ β.hom) ≫ (p₂ ∣_ V) = arrow ≫ z ∧
      IsPullback (u ≫ β.hom) arrow (p₂ ∣_ V) z := by
  intro O V d pts C B S y hV p₁ p₂ W inc mk T m H H' D J u r z
  obtain ⟨θ,e,chart,hpoly,hx,hideal,he,h₁,h₂,b₁,b₂,hu,_,_,comm,_⟩ :=
    n7GenericSchemeSquare M π hirr A f hproj j i
  obtain ⟨closed,other,g₁,g₂,_,v,_,pb⟩ := n7TensorHyperplanePullback ↥M A f hproj j i
  obtain ⟨unique,coords⟩ := n7TensorOpenCoordinates ↥M A f hproj j
  have same : other = chart := unique.unique ⟨g₁,g₂⟩ ⟨h₁,h₂⟩
  subst other
  let β := n7GenericSpecIso θ ≪≫ chart
  let β₀ := n7GenericSpecIso e
  haveI : IsClosedImmersion u := hu
  have square := n7ChangeCorner β₀ (r ≫ chart.hom) (u ≫ β.hom) (Spec.map v)
    (p₂ ∣_ V) z comm pb
  exact ⟨θ,e,chart,v,hpoly,hx,hideal,he,h₁,h₂,(coords chart h₁ h₂).1,
    b₁,b₂,hu,inferInstance,closed,comm,square.w,square⟩

#print axioms n7GenericHyperplaneBaseChange
end
end Q484.PackSeven
