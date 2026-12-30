import JMapSevenN6ActualSectionProjection
import Q484.Projection.Combine

open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.Projection
open ProjectiveChart
noncomputable section
open scoped Classical
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.weightedGradedAlgebra sectionAlgebra
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxSize 4096

private theorem n6BoundsScalar {K J : Type} [Field K] (Y : Over (Spec (.of K)))
    (π : Y.left ⟶ space J K) (base : π ≫ projection J K = Y.hom)
    (j : J) (aff : IsAffineOpen (π ⁻¹ᵁ U K j)) (r : K) :
    (π.app (U K j)).hom (chartEquiv K j (MvPolynomial.C r)) =
      algebraMap K Γ(Y.left,π ⁻¹ᵁ U K j) r := by
  have sq := IsAffineOpen.SpecMap_appLE_fromSpec π (affine_U K j) aff le_rfl
  rw [Scheme.Hom.appLE_eq_app] at sq
  have scalars : CommRingCat.ofHom ((chartEquiv K j).toRingHom.comp MvPolynomial.C) ≫
      π.app (U K j) = CommRingCat.ofHom (algebraMap K Γ(Y.left,π ⁻¹ᵁ U K j)) := by
    apply Spec.map_injective
    rw [Spec.map_comp,← chart_projection,← Category.assoc (affine_U K j).isoSpec.inv]
    change Spec.map (π.app (U K j)) ≫ (affine_U K j).fromSpec ≫ projection J K = _
    rw [← Category.assoc (Spec.map (π.app (U K j))),sq,Category.assoc,base]
    exact sectionAlgebra_fromSpec (A := Y) _ aff
  exact ConcreteCategory.congr_hom scalars r

private theorem n6BoundsFixed {K H B I : Type} [Field K] [CharZero K]
    [Fintype H] [Fintype I] [CommRing B] [IsDomain B] [Algebra K B]
    [Algebra (MvPolynomial H K) B] [FaithfulSMul (MvPolynomial H K) B]
    [Module.Finite (MvPolynomial H K) B]
    (hc : ∀ r : K, algebraMap (MvPolynomial H K) B (MvPolynomial.C r) = algebraMap K B r)
    (z : I → B) {m : ℕ}
    (b : Module.Basis (Fin m) (FractionRing (MvPolynomial H K)) (FractionRing B))
    (w : Fin m → B) (A : Matrix (Fin m) (Fin m) (MvPolynomial H K)) (δ : B)
    (hb : ∀ l, algebraMap B (FractionRing B) (w l) = b l)
    (hA : (algebraMap (MvPolynomial H K) (FractionRing (MvPolynomial H K))).mapMatrix A =
      Algebra.traceMatrix (FractionRing (MvPolynomial H K)) b)
    (hδ : algebraMap (MvPolynomial H K) B A.det = δ) :
    SectionBounds K z (fun l => algebraMap (MvPolynomial H K) B (MvPolynomial.X l)) w δ := by
  have tower : IsScalarTower K (MvPolynomial H K) B :=
    IsScalarTower.of_algebraMap_eq fun r => (hc r).symm
  obtain ⟨first,second,dim⟩ := fractionTower (MvPolynomial H K) B
  have sep : Algebra.IsSeparable (FractionRing (MvPolynomial H K)) (FractionRing B) := by
    infer_instance
  have normal : IsIntegrallyClosed (MvPolynomial H K) :=
    UniqueFactorizationMonoid.instIsIntegrallyClosed
  rw [← hδ]
  exact (combine_chart (F := K) (B := B) (σ := H) (ι := Fin m)
    (K := FractionRing (MvPolynomial H K)) (L := FractionRing B) z b w hb A hA).2

/-- The norm hypothesis is that of BoundAt on the original section algebra.
The trace basis, determinant and all frame coordinates precede the complex embedding. -/
theorem n6ActualSectionBounds {K I : Type} [Field K] [CharZero K] [Fintype I] {g : ℕ}
    (Y : Over (Spec (.of K))) [IsIntegral Y.left]
    (π : Y.left ⟶ space (Option (Fin g)) K)
    [Nonempty (π ⁻¹ᵁ U K (none : Option (Fin g)))]
    (base : π ≫ projection (Option (Fin g)) K = Y.hom)
    (L : Y.left.Modules) (t : I → Γ(L,⊤)) (i : I) :
    let j : Option (Fin g) := none
    let W := π ⁻¹ᵁ U K j
    let q := (π.app (U K j)).hom.comp (chartEquiv K j).toRingHom
    ∀ (_aff : IsAffineOpen W) (hw : W = n6SectionStalkOpen L (t i)),
    letI := q.toAlgebra
    ∀ [FaithfulSMul (poly K j) Γ(Y.left,W)] [Module.Finite (poly K j) Γ(Y.left,W)]
      (m : ℕ) (b : Module.Basis (Fin m) (frac K j) (FractionRing Γ(Y.left,W)))
      (w : Fin m → Γ(Y.left,W)) (A : Matrix (Fin m) (Fin m) (poly K j))
      (δ : Γ(Y.left,W)),
      (∀ l, algebraMap Γ(Y.left,W) (FractionRing Γ(Y.left,W)) (w l) = b l) →
      (toFrac K j).mapMatrix A = Algebra.traceMatrix (frac K j) b →
      q A.det = δ →
      SectionBounds K (fun l => n6SectionRatioRes L t i l hw.le)
        (fun l => q (MvPolynomial.X l)) w δ := by
  intro j W q aff hw
  letI := q.toAlgebra
  intro faith finite m b w A δ hb hA hδ
  have hc : ∀ r : K, q (MvPolynomial.C r) = algebraMap K Γ(Y.left,W) r :=
    n6BoundsScalar Y π base j aff
  exact n6BoundsFixed (K := K) (H := {l : Option (Fin g) // l ≠ j})
    (B := Γ(Y.left,W)) hc (fun l => n6SectionRatioRes L t i l hw.le) b w A δ hb hA hδ

#print axioms n6ActualSectionBounds
end
end Q484.Projection
