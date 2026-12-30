import Mathlib

open CategoryTheory AlgebraicGeometry
attribute [local instance] MvPolynomial.algebraMvPolynomial

set_option backward.isDefEq.respectTransparency false in
theorem Q484.Local.n9ProjectiveChartPolynomialBaseChange :
open CategoryTheory AlgebraicGeometry in
∀ {I K L : Type} [Field K] [Field L] (i : I)
    (s : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)),
    let σ := {j : I // j ≠ i}
    let φ : K →+* L := (Spec.preimage s).hom
    let g := Spec.map (CommRingCat.ofHom (MvPolynomial.map φ : MvPolynomial σ K →+* MvPolynomial σ L))
    let cK := Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial σ K))
    let cL := Spec.map (CommRingCat.ofHom (MvPolynomial.C : L →+* MvPolynomial σ L))
    IsPullback g cL cK s := by
  intro I K L _ _ i s
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = s := ⟨_, Spec.map_preimage s⟩
  simp only [Spec.preimage_map]
  letI : Algebra K L := φ.hom.toAlgebra
  exact (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout K L
      (MvPolynomial {j : I // j ≠ i} K) (MvPolynomial {j : I // j ≠ i} L))).flip
