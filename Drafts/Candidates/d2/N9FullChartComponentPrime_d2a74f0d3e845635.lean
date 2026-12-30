import N9ChartComponentPrime
import N9FullChartCutSpectrum

theorem Q484.Local.n9FullChartComponentPrime : ∀ {I L : Type} [Field L] {R B : AlgebraicGeometry.Scheme.{0}}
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
      (D : Set B) (hT : IsClosed T) (hDT : D ⊆ T)
      (hmax : ∀ S : Set B, IsIrreducible S → D ⊆ S → S ⊆ T → S ⊆ D)
      (hx : closure ({j x.val} : Set B) = D),
      let A := ↥(R.presheaf.obj (Opposite.op V))
      let J := Ideal.span ({a} : Set A)
      let p := hV.primeIdealOf x
      let Z := PrimeSpectrum.zeroLocus (J : Set A)
      let E : Set ↥Z := {q | j (hV.fromSpec q.val) ∈ D}
      E ∈ irreducibleComponents ↥Z ∧
        p.asIdeal ∈ J.minimalPrimes ∧
        (Subtype.val : ↥Z → PrimeSpectrum A) '' E = PrimeSpectrum.zeroLocus (p.asIdeal : Set A) := by
  intro I L inst R B j μ e fs k i W hj F G U V s a T hV x hemb D hT hDT hmax hx
  have hcut := (Q484.Local.n9FullChartCutSpectrum j μ e fs k i W hj hV).1
  exact Q484.Local.n9ChartComponentPrime (fun y : R => j y) hemb T D hT hDT hmax
    hV x hx a hcut
