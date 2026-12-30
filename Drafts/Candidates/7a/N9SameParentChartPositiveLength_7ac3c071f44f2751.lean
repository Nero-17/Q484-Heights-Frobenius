import Mathlib
import N9SameParentGenericPrime
import N9ActualChartSectionNonzero
import N9AffineStalkGerm
import N9SpecifiedStalkInputs
open AlgebraicGeometry CategoryTheory Q484.Local
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
theorem Q484.Local.n9SameParentChartPositiveLength :
∀ {I L : Type} [Field L] {R B : AlgebraicGeometry.Scheme.{0}}
    [AlgebraicGeometry.IsIntegral R]
    (π : Quiver.Hom R (AlgebraicGeometry.Spec (CommRingCat.of L)))
    [AlgebraicGeometry.LocallyOfFiniteType π]
    (j : Quiver.Hom R B) (μ : Quiver.Hom B B)
    (e : Quiver.Hom B (Q484.Projection.ProjectiveChart.space I L))
    (fs : List ↥(Q484.Projection.ProjectiveChart.grading I L 1))
    (k : Fin fs.length) (i : I) (W : Set B) (hj : Set.range j = W),
    letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
    let F : Quiver.Hom B (Q484.Projection.ProjectiveChart.space I L) :=
      CategoryTheory.CategoryStruct.comp μ e
    let G : Quiver.Hom R (Q484.Projection.ProjectiveChart.space I L) :=
      CategoryTheory.CategoryStruct.comp j F
    let U := Q484.Projection.ProjectiveChart.U L i
    let V := (TopologicalSpace.Opens.map G.base).obj U
    let s := Q484.Projection.ProjectiveChart.chartEquiv L i
      (Q484.Projection.ProjectiveChart.specialize L i (fs.get k).val)
    let a := (G.app U).hom s
    let T := W ∩ F ⁻¹' (↑(AlgebraicGeometry.Proj.basicOpen
      (Q484.Projection.ProjectiveChart.grading I L) (fs.get k).val) : Set (Q484.Projection.ProjectiveChart.space I L))ᶜ
    ∀ (hV : AlgebraicGeometry.IsAffineOpen V) (x : V)
      (havoid : ¬ W ⊆ F ⁻¹' (↑(AlgebraicGeometry.Proj.basicOpen
        (Q484.Projection.ProjectiveChart.grading I L) (fs.get k).val) : Set (Q484.Projection.ProjectiveChart.space I L))ᶜ)
      (hemb : Topology.IsEmbedding (fun y : R => j y))
      (hT : IsClosed T) (η : B) (hx : j x.val = η)
      (C : Set ↥T) (hC : C ∈ irreducibleComponents ↥T)
      (hη : closure ({η} : Set B) = (Subtype.val : ↥T → B) '' C),
      let D := closure ({η} : Set B)
      let A := ↥(R.presheaf.obj (Opposite.op V))
      let J := Ideal.span ({a} : Set A)
      let p := hV.primeIdealOf x
      let Z := PrimeSpectrum.zeroLocus (J : Set A)
      let E : Set ↥Z := {q | j (hV.fromSpec q.val) ∈ D}
      let S := ↥(R.presheaf.stalk x.val)
      let g := (R.presheaf.germ V x.val x.property).hom a
      E ∈ irreducibleComponents ↥Z ∧
        p.asIdeal ∈ J.minimalPrimes ∧
        (Subtype.val : ↥Z → PrimeSpectrum A) '' E = PrimeSpectrum.zeroLocus (p.asIdeal : Set A) ∧
        IsDomain A ∧ IsNoetherianRing A ∧ a ≠ 0 ∧
        Ideal.span ({g} : Set S) ≠ ⊤ ∧
        Module.length S (S ⧸ Ideal.span ({g} : Set S)) ≠ ⊤ ∧
        0 < (Ring.ord S g).toNat := by
  intro I L inst R B intR π hπ j μ e fs k i W hj F G U V s a T hV x havoid hemb hT η hx C hC hη D A J p Z E S g
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  haveI hdom : IsDomain A := @AlgebraicGeometry.IsIntegral.component_integral R _ V ⟨x⟩
  have htop : V ≤ π ⁻¹ᵁ ⊤ := by simp
  let f := (π.appLE ⊤ V htop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom
  letI : Algebra L A := f.toAlgebra
  have hft : f.FiniteType :=
    (π.finiteType_appLE (isAffineOpen_top _) hV htop).comp
      (RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (CommRingCat.of L)).symm.commRingCatIsoToRingEquiv.surjective)
  letI : Algebra.FiniteType L A := hft
  haveI hnoeth : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing L A
  have ha : a ≠ 0 := by
    apply n9ActualChartSectionNonzero j μ e fs k i hV ⟨x.val, x.property⟩
    rw [hj]
    exact havoid
  obtain ⟨hE, hp, himage⟩ :=
    n9SameParentGenericPrime j μ e fs k i W hj.subset hV x hemb hT η hx C hC hη
  obtain ⟨equiv, hequiv⟩ := n9AffineStalkGerm hV x
  have hcoord : g = ((1 : Sˣ) : S) * equiv (algebraMap A (Localization.AtPrime p.asIdeal) a) := by
    rw [Units.val_one, one_mul]
    exact (hequiv a).symm
  have hs := n9SpecifiedStalkInputs a ha E hE p hp himage equiv g 1 hcoord
  have hpos : 0 < Ring.ord S g :=
    Module.length_pos_iff.mpr (Ideal.Quotient.nontrivial_iff.mpr hs.1)
  exact ⟨hE, hp, himage, hdom, hnoeth, ha, hs.1, hs.2, ENat.toNat_pos (ne_of_gt hpos) hs.2⟩
