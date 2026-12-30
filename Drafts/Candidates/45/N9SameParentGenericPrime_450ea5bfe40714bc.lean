import N9FullChartComponentPrime
import N9CutComponentAmbientMax

theorem Q484.Local.n9SameParentGenericPrime :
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
      (C : Set ↥T) (hC : C ∈ irreducibleComponents ↥T)
      (hη : closure ({η} : Set B) = (Subtype.val : ↥T → B) '' C),
      let D := closure ({η} : Set B)
      let A := ↥(R.presheaf.obj (Opposite.op V))
      let J := Ideal.span ({a} : Set A)
      let p := hV.primeIdealOf x
      let Z := PrimeSpectrum.zeroLocus (J : Set A)
      let E : Set ↥Z := {q | j (hV.fromSpec q.val) ∈ D}
      E ∈ irreducibleComponents ↥Z ∧
        p.asIdeal ∈ J.minimalPrimes ∧
        (Subtype.val : ↥Z → PrimeSpectrum A) '' E = PrimeSpectrum.zeroLocus (p.asIdeal : Set A) := by
  intro I L _ R B j μ e fs k i W hj
  dsimp only
  intro hV x hemb hT η hx C hC hη
  refine Q484.Local.n9FullChartComponentPrime j μ e fs k i W hj hV x hemb
    (closure ({η} : Set B)) hT ?_ ?_ ?_
  · rw [hη]
    rintro y ⟨z, _, rfl⟩
    exact z.property
  · rw [hη]
    exact Q484.Local.n9CutComponentAmbientMax _ C hC
  · rw [hx]
