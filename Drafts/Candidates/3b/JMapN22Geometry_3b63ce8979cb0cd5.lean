import JMapN22Kernel
import Q484.CrystalFull.JetSectionCoords

namespace Q484.Crystal
open WeierstrassCurve.Affine Q484.CrystalFull IsLocalRing

/-- A torsion comparison on the elliptic quotient suffices. The comparison
is not required on the universal extension. The same section gives both
integral coordinates and the long-model Y coordinate. -/
theorem n22Geometry {R F k G : Type*} [CommRing R] [IsLocalRing R]
    [Field F] [Field k] [DecidableEq F] [DecidableEq k] [AddCommGroup G]
    (i : R →+* F) (π : R →+* k)
    (E : WeierstrassCurve F) (D : WeierstrassCurve k)
    [E.IsElliptic] [D.IsElliptic]
    (r : E.toAffine.Point →+ D.toAffine.Point)
    (hr : TracePointResidue i π E D r)
    (f : G →+ E.toAffine.Point) [Module R f.ker] (hf : Function.Surjective f)
    (p N : ℕ) [CharP (ResidueField R) p] (hp : ¬ p ∣ N)
    (compareTorsion : {P : E.toAffine.Point // N • P = 0} ≃
      {T : D.toAffine.Point // N • T = 0})
    (hcomp : ∀ P, (compareTorsion P).val = r P.val)
    (a₁ a₃ : R) (h₁ : i a₁ = E.a₁) (h₃ : i a₃ = E.a₃)
    (T : D.toAffine.Point) (ht : N • T = 0) (hn : T ≠ 0) :
    ∃ S : G, N • S = 0 ∧ r (f S) = T ∧ f S ≠ 0 ∧
      (∀ S' : G, N • S' = 0 → r (f S') = T → S' = S) ∧
      ∃ x y : R, i x = affineCoords E.toAffine (f S) false ∧
        i y = affineCoords E.toAffine (f S) true ∧
        π x = affineCoords D.toAffine T false ∧ π y = affineCoords D.toAffine T true ∧
        i (2*y + a₁*x + a₃) = 2 * affineCoords E.toAffine (f S) true +
          E.a₁ * affineCoords E.toAffine (f S) false + E.a₃ := by
  let P := compareTorsion.symm ⟨T, ht⟩
  have hP : r P.val = T := by
    rw [← hcomp]
    exact congrArg Subtype.val (compareTorsion.apply_symm_apply ⟨T,ht⟩)
  obtain ⟨S,⟨hs,ts⟩,uniq⟩ :=
    n22PrimeToResidueCorrection R p N hp f P.val P.property (hf P.val)
  have hred : r (f S) = T := (congrArg r hs).trans hP
  have nz : r (f S) ≠ 0 := fun h => hn (hred.symm.trans h)
  refine ⟨S,ts,hred,fun h => nz (by rw [h,map_zero]),?_,?_⟩
  · intro S' ht' hr'
    let Q : {P : E.toAffine.Point // N • P = 0} :=
      ⟨f S', by rw [← map_nsmul,ht',map_zero]⟩
    have heq : Q = P := by
      apply compareTorsion.injective
      apply Subtype.ext
      rw [hcomp,hcomp,hP]
      exact hr'
    exact uniq S' ⟨congrArg Subtype.val heq,ht'⟩
  · obtain ⟨x,y,hx,hy,rx,ry⟩ := jetSection_coords i π E D r hr (f S) nz
    rw [hred] at rx ry
    refine ⟨x,y,hx,hy,rx,ry,?_⟩
    simp only [map_add,map_mul,map_ofNat,hx,hy,h₁,h₃]

end Q484.Crystal
