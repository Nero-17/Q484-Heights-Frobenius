import JMapSevenN7FullCoefficientExtension
import JMapSevenN7ChartTensorKernel
import JMapSevenN7FullChartFlat

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
open Q484.Main Q484.Geometry
open scoped CategoryTheory.MonObj TensorProduct
namespace Q484.PackSeven
noncomputable section
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

private theorem n7GenericImage {R T S : Type} [CommRing R] [CommRing T] [CommRing S]
    (m : R →+* T) (θ : T ≃+* S) (H : Ideal R) (z : R) (y : S)
    (hm : H.map m = (Ideal.span (Set.range (fun _ : Unit => z))).map m)
    (hz : θ (m z) = y) :
    let α := θ.toRingHom.comp m
    H.map α = Ideal.span {y} ∧
    (H.map m).map θ.toRingHom = Ideal.span {y} ∧
    ∃ e : (T ⧸ H.map m) ≃+* (S ⧸ Ideal.span {y}),
      ∀ x : T, e (Ideal.Quotient.mk (H.map m) x) = Ideal.Quotient.mk (Ideal.span {y}) (θ x) := by
  intro α
  have image : α '' Set.range (fun _ : Unit => z) = {y} := by
    ext a
    constructor
    · rintro ⟨_,⟨_,rfl⟩,rfl⟩
      exact hz
    · intro ha
      exact ⟨z,⟨(),rfl⟩,hz.trans (Set.mem_singleton_iff.mp ha).symm⟩
  have eq : (H.map m).map θ.toRingHom = Ideal.span {y} := by
    rw [hm,Ideal.map_map,Ideal.map_span]
    exact congrArg Ideal.span image
  exact ⟨(Ideal.map_map (I := H) m θ.toRingHom).symm.trans eq,eq,
    Ideal.quotientEquiv (H.map m) (Ideal.span {y}) θ eq.symm,fun _ => rfl⟩

def N7GenericHyperplaneAgreement {O F I S : Type}
    [CommRing O] [Field F] [Algebra O F] [CommRing S] [Algebra F S]
    (π : O) (C : Ideal (MvPolynomial I O)) (y : I → S) (i : I) : Prop :=
  let R := MvPolynomial I O ⧸ C
  let t := algebraMap O R π
  let z := fun k : I => Ideal.Quotient.mk C (MvPolynomial.X k)
  let H := JPGeoSatIdeal t (Ideal.span (Set.range (fun _ : Unit => z i)))
  let m := algebraMap R (Localization.Away t)
  let E := MvPolynomial.aeval (R := F) y
  ∃ θ : Localization.Away t ≃+* S,
    let α := θ.toRingHom.comp m
    (∀ q : MvPolynomial I O, θ (m (Ideal.Quotient.mk C q)) =
      E (MvPolynomial.map (algebraMap O F) q)) ∧
    (∀ k : I, α (z k) = y k) ∧
    (∀ a : O, α (algebraMap O R a) = algebraMap F S (algebraMap O F a)) ∧
    H.map α = Ideal.span {y i} ∧
    (H.map m).map θ.toRingHom = Ideal.span {y i} ∧
    ∃ e : (Localization.Away t ⧸ H.map m) ≃+* (S ⧸ Ideal.span {y i}),
      ∀ x : Localization.Away t, e (Ideal.Quotient.mk (H.map m) x) =
        Ideal.Quotient.mk (Ideal.span {y i}) (θ x)

private theorem n7GenericCompose {O F I S : Type}
    [CommRing O] [Field F] [Algebra O F] [CommRing S] [Algebra F S]
    (π : O) (C : Ideal (MvPolynomial I O)) (D : Ideal (MvPolynomial I F))
    (y : I → S) (i : I)
    (base : N7CoefficientAgreement (O := O) (F := F) π C D)
    (flat : n7FullFlatConclusion O (MvPolynomial I O ⧸ C) π
      (Ideal.Quotient.mk C (MvPolynomial.X i)))
    (e : (MvPolynomial I F ⧸ D) ≃ₐ[F] S)
    (eval : ∀ q, e (Ideal.Quotient.mk D q) = MvPolynomial.aeval (R := F) y q)
    (vars : ∀ k, e (Ideal.Quotient.mk D (MvPolynomial.X k)) = y k) :
    N7GenericHyperplaneAgreement (O := O) (F := F) π C y i := by
  obtain ⟨_,g,hq,hc,hx⟩ := base
  unfold N7GenericHyperplaneAgreement
  intro R t z H m E
  let θ : Localization.Away t ≃+* S := g.trans e.toRingEquiv
  refine ⟨θ,?_⟩
  intro α
  have hv (k : I) : α (z k) = y k := (congrArg e (hx k)).trans (vars k)
  refine ⟨fun q => (congrArg e (hq q)).trans (eval _),hv,?_,?_⟩
  · intro a
    exact (congrArg e (hc a)).trans ((eval _).trans
      (MvPolynomial.aeval_C y (algebraMap O F a)))
  · exact n7GenericImage m θ H (z i) (y i) flat.2.2.1 (hv i)

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]

theorem n7GenericChartHyperplane {K : Type} [Field K] [Algebra K L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    [Algebra K M] [IsScalarTower K M L] (π : n7_integer_ring M) (hirr : Irreducible π)
    (A : AbelianVariety K) {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hproj : f ≫ projection I K = A.variety.hom) (j i : I) :
    let O := n7_integer_ring M
    let V := f ⁻¹ᵁ U K j
    let d := fun k : I => f.app (U K j) (sectionEquiv K j (ratio K j k))
    let T := {v : I → L | ∃ (Q : A.pointsOver L)
      (h : inChart (Q.toMul.left ≫ f) j),
      ∀ k, v k = affineCoord (Q.toMul.left ≫ f) j h k}
    let C := n7FullChartKernel ((valuationSubring p L).subtype.comp (n7_integer_map M)) T
    N7GenericHyperplaneAgreement (O := ↥O) (F := ↥M) (I := I)
      (S := ↥M ⊗[K] Γ(A.variety.left,V)) π C (fun k => (1 : M) ⊗ₜ[K] d k) i := by
  intro O V d T C
  let D := n7FullChartKernel (algebraMap M L) T
  obtain ⟨_,e,eval,vars⟩ := n7ChartTensorKernel (K := K) ↥M L A f hproj j
  exact n7GenericCompose (O := ↥O) (F := ↥M) (I := I)
    (S := ↥M ⊗[K] Γ(A.variety.left,V)) π C D (fun k => (1 : M) ⊗ₜ[K] d k) i
    (n7FullCoefficientExtension M π hirr A f hproj j)
    (n7FullChartFlat M π hirr A f hproj j i) e eval vars

#print axioms N7GenericHyperplaneAgreement
#print axioms n7GenericChartHyperplane
end
end Q484.PackSeven
