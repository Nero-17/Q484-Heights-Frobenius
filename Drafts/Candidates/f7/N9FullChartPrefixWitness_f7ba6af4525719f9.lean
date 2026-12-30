import Mathlib
import Q484.Projection.Divisor
import N9CutComponentImage
import N9FiniteChartPreimage
import N9FullChartCutSpectrum
open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart Q484.Local
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem Q484.Local.n9FullChartPrefixWitness :
∀ {I L : Type} [Field L] {R B : AlgebraicGeometry.Scheme.{0}}
    (j : Quiver.Hom R B) [AlgebraicGeometry.IsClosedImmersion j]
    (μ : Quiver.Hom B B) [AlgebraicGeometry.IsFinite μ]
    (e : Quiver.Hom B (Q484.Projection.ProjectiveChart.space I L))
    [AlgebraicGeometry.IsClosedImmersion e]
    (fs : List ↥(Q484.Projection.ProjectiveChart.grading I L 1))
    (k : Fin fs.length) (W : Set B) (hj : Set.range j = W),
    letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
    let F : Quiver.Hom B (Q484.Projection.ProjectiveChart.space I L) :=
      CategoryTheory.CategoryStruct.comp μ e
    let G : Quiver.Hom R (Q484.Projection.ProjectiveChart.space I L) :=
      CategoryTheory.CategoryStruct.comp j F
    let H := F ⁻¹' (↑(AlgebraicGeometry.Proj.basicOpen
      (Q484.Projection.ProjectiveChart.grading I L) (fs.get k).val) : Set (Q484.Projection.ProjectiveChart.space I L))ᶜ
    ∀ E ∈ irreducibleComponents ↥(W ∩ H : Set B),
      ∃ i : I,
        let U := Q484.Projection.ProjectiveChart.U L i
        let V := (TopologicalSpace.Opens.map G.base).obj U
        let s := Q484.Projection.ProjectiveChart.chartEquiv L i
          (Q484.Projection.ProjectiveChart.specialize L i (fs.get k).val)
        let r := (G.app U).hom s
        ∃ x : ↥V, AlgebraicGeometry.IsAffineOpen V ∧
          closure ({j x.val} : Set B) = (Subtype.val : ↥(W ∩ H : Set B) → B) '' E ∧
          ∀ y : R, y ∈ V → (j y ∈ W ∩ H ↔ y ∈ R.zeroLocus (U := V)
            ({r} : Set ↥(R.presheaf.obj (Opposite.op V)))) := by
  intro I L inst R B j hjc μ hμ e he fs k W hj F G H E hE
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  have hW : IsClosed W := by
    rw [← hj]
    exact j.isClosedEmbedding.isClosed_range
  have hH : IsClosed H :=
    (Proj.basicOpen (grading I L) (fs.get k).val).isOpen.isClosed_compl.preimage F.continuous
  obtain ⟨hcl, hirr, hsub, _⟩ := n9CutComponentImage W H hW hH E hE
  have hgen := hirr.closure_genericPoint hcl
  have hx : hirr.genericPoint ∈ (Subtype.val : ↥(W ∩ H : Set B) → B) '' E := by
    apply hgen.subset
    exact subset_closure (Set.mem_singleton _)
  obtain ⟨y, hy⟩ := hj.symm.subset (hsub hx).1
  have hc : ∀ z : space I L, ∃ i : I, z ∈ U L i := by
    intro z
    apply TopologicalSpace.Opens.mem_iSup.mp
    rw [cover I L]
    trivial
  have hfin := n9FiniteChartPreimage j μ e (U L) (affine_U L) hc
  haveI : AlgebraicGeometry.IsFinite G := hfin.1
  obtain ⟨i, hi⟩ := hc (G y)
  have hV := (affine_U L i).preimage G
  refine ⟨i, ⟨y, hi⟩, hV, ?_, (n9FullChartCutSpectrum j μ e fs k i W hj.subset hV).1⟩
  change closure ({j y} : Set B) = _
  rw [hy]
  exact hgen
