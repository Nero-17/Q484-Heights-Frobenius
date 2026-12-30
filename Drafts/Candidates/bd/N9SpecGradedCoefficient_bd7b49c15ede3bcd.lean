import Mathlib
import Q484.Projection.ProjectiveChart
open AlgebraicGeometry Q484.Projection.ProjectiveChart
set_option backward.isDefEq.respectTransparency false in
theorem Q484.Local.n9SpecGradedCoefficient :
open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart in
∀ (I : Type) {K L : Type} [Field K] [Field L]
    (s : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)),
    ∃ g : GradedRingHom (grading I K) (grading I L),
      g.toRingHom = MvPolynomial.map (Spec.preimage s).hom ∧
      Spec.map (Spec.preimage s) = s ∧
      (∀ i : I, g (MvPolynomial.X i) = MvPolynomial.X i) ∧
      ∀ a : K, g (MvPolynomial.C a) = MvPolynomial.C ((Spec.preimage s).hom a) := by
  intro I K L _ _ s
  let g : GradedRingHom (grading I K) (grading I L) :=
    { toRingHom := MvPolynomial.map (Spec.preimage s).hom
      map_mem := by
        intro n x hx
        exact MvPolynomial.IsHomogeneous.map (show x.IsHomogeneous n from hx)
          (Spec.preimage s).hom }
  exact ⟨g, rfl, Spec.map_preimage s, fun i => MvPolynomial.map_X (Spec.preimage s).hom i,
    fun a => MvPolynomial.map_C (Spec.preimage s).hom a⟩
