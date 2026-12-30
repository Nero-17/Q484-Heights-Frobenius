import Mathlib
import N9SameParentGenericPrime
import N9CutComponentAmbientMax
import N9AffineStalkGerm
import N9SpecifiedStalkInputs

open Q484.Local
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
theorem Q484.Local.n9IncidentSliceStalkLength :
∀ {I L : Type} [Field L] {R B : AlgebraicGeometry.Scheme.{0}}
    (j : Quiver.Hom R B) (μ : Quiver.Hom B B)
    (e : Quiver.Hom B (Q484.Projection.ProjectiveChart.space I L))
    (fs : List ↥(Q484.Projection.ProjectiveChart.grading I L 1))
    (k : Fin fs.length) (i : I) (W : Set B) (hj : Set.range j ⊆ W),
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
      (hemb : Topology.IsEmbedding (fun y : R => j y))
      (hT : IsClosed T) (η : B) (hx : j x.val = η)
      (Znext : Set B) (hsub : T ⊆ Znext) (hz : η ∈ T)
      (Dnext : Set ↥Znext) (hDnext : Dnext ∈ irreducibleComponents ↥Znext)
      (hη : closure ({η} : Set B) = (Subtype.val : ↥Znext → B) '' Dnext),
      let A := ↥(R.presheaf.obj (Opposite.op V))
      let S := ↥(R.presheaf.stalk x.val)
      let g : S := (R.presheaf.germ V x.val x.property).hom a
      ∀ [IsDomain A] [IsNoetherianRing A] (ha : a ≠ 0),
        (∃ C ∈ irreducibleComponents ↥T,
          closure ({η} : Set B) = (Subtype.val : ↥T → B) '' C) ∧
        (hV.primeIdealOf x).asIdeal ∈ (Ideal.span ({a} : Set A)).minimalPrimes ∧
        ∀ (b : S) (v : Sˣ), b = (v : S) * g →
          Ideal.span ({b} : Set S) ≠ ⊤ ∧
          Module.length S (S ⧸ Ideal.span ({b} : Set S)) ≠ ⊤ := by
  intro I L _ R B j μ e fs k i W hj
  dsimp only
  intro hV x hemb hT η hx Znext hsub hz Dnext hDnext hη
  intro _ _ ha
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  let T := W ∩ (CategoryTheory.CategoryStruct.comp μ e) ⁻¹' (↑(AlgebraicGeometry.Proj.basicOpen
      (Q484.Projection.ProjectiveChart.grading I L) (fs.get k).val) : Set (Q484.Projection.ProjectiveChart.space I L))ᶜ
  let z : ↥T := ⟨η, hz⟩
  let C := irreducibleComponent z
  have hC : C ∈ irreducibleComponents ↥T := irreducibleComponent_mem_irreducibleComponents z
  let D := (Subtype.val : ↥T → B) '' C
  have hcl : IsClosed D := hT.isClosedEmbedding_subtypeVal.isClosedMap C
    (isClosed_of_mem_irreducibleComponents C hC)
  have hle : closure ({η} : Set B) ⊆ D :=
    closure_minimal (Set.singleton_subset_iff.mpr ⟨z, mem_irreducibleComponent, rfl⟩) hcl
  have hmax := n9CutComponentAmbientMax Znext Dnext hDnext
  have hEq : closure ({η} : Set B) = D := by
    refine Set.Subset.antisymm hle ?_
    rw [hη]
    apply hmax D (hC.1.image (Subtype.val : ↥T → B) continuous_subtype_val.continuousOn)
    · exact hη ▸ hle
    · rintro _ ⟨y, _, rfl⟩
      exact hsub y.property
  have hp := n9SameParentGenericPrime j μ e fs k i W hj hV x hemb hT η hx C hC hEq
  refine ⟨⟨C, hC, hEq⟩, hp.2.1, ?_⟩
  intro b v hb
  obtain ⟨equiv, hequiv⟩ := n9AffineStalkGerm hV x
  refine n9SpecifiedStalkInputs _ ha _ hp.1 _ hp.2.1 hp.2.2 equiv b v ?_
  rw [hequiv]
  exact hb
