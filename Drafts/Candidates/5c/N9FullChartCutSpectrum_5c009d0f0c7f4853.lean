import Mathlib
import Q484.Projection.Divisor

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
theorem Q484.Local.n9FullChartCutSpectrum :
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
    ∀ hV : AlgebraicGeometry.IsAffineOpen V,
      (∀ y : R, y ∈ V → (j y ∈ T ↔ y ∈ R.zeroLocus (U := V)
        ({a} : Set ↥(R.presheaf.obj (Opposite.op V))))) ∧
      (fun q => j (hV.fromSpec q)) ⁻¹' T =
        PrimeSpectrum.zeroLocus (↑(Ideal.span ({a} : Set ↥(R.presheaf.obj (Opposite.op V)))) :
          Set ↥(R.presheaf.obj (Opposite.op V))) := by
  intro I L inst R B j μ e fs k i W hj F G U V s a T hV
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  have hbasic : R.basicOpen (U := V) a =
      (TopologicalSpace.Opens.map G.base).obj
        (Proj.basicOpen (grading I L) (MvPolynomial.X i * (fs.get k).val)) := by
    rw [basicOpen_specialize L i (fs.get k).val (fs.get k).property]
    exact (Scheme.preimage_basicOpen G (U := U) s).symm
  rw [Proj.basicOpen_mul] at hbasic
  have hcut : ∀ y : R, y ∈ V → (j y ∈ T ↔ y ∈ R.zeroLocus (U := V) {a}) := by
    intro y hy
    rw [Scheme.zeroLocus_singleton, hbasic]
    change (j y ∈ W ∧ G y ∉ Proj.basicOpen (grading I L) (fs.get k).val) ↔
      ¬ (y ∈ V ∧ G y ∈ Proj.basicOpen (grading I L) (fs.get k).val)
    exact ⟨fun h h' => h.2 h'.2, fun h => ⟨hj ⟨y, rfl⟩, fun hx => h ⟨hy, hx⟩⟩⟩
  refine ⟨hcut, ?_⟩
  rw [PrimeSpectrum.zeroLocus_span, ← hV.fromSpec_preimage_zeroLocus]
  ext q
  apply hcut
  change hV.fromSpec q ∈ (V : Set R)
  rw [← hV.range_fromSpec]
  exact ⟨q, rfl⟩
