import Mathlib
import Q484.Projection.Divisor
import N9FullChartCutSpectrum

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
theorem Q484.Local.n9ActualChartSectionNonzero :
∀ {I L : Type} [Field L] {R B : AlgebraicGeometry.Scheme.{0}} [AlgebraicGeometry.IsIntegral R]
    (j : Quiver.Hom R B) (μ : Quiver.Hom B B)
    (e : Quiver.Hom B (Q484.Projection.ProjectiveChart.space I L))
    (fs : List ↥(Q484.Projection.ProjectiveChart.grading I L 1))
    (k : Fin fs.length) (i : I),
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
    let cut := F ⁻¹' (↑(AlgebraicGeometry.Proj.basicOpen
      (Q484.Projection.ProjectiveChart.grading I L) (fs.get k).val) : Set (Q484.Projection.ProjectiveChart.space I L))ᶜ
    ∀ (_ : AlgebraicGeometry.IsAffineOpen V), (↑V : Set R).Nonempty →
      ¬ (Set.range j ⊆ cut) → a ≠ 0 := by
  intro I L inst R B intR j μ e fs k i F G U V s a cut hV hne hav
  let := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  let D := Proj.basicOpen (grading I L) (fs.get k).val
  have hopen : IsOpen (Set.preimage (fun x : R => G x) (↑D : Set (space I L))) := D.isOpen.preimage G.continuous
  have hnon : (Set.preimage (fun x : R => G x) (↑D : Set (space I L))).Nonempty := by
    by_contra hn
    apply hav
    rintro _ ⟨x, rfl⟩
    exact fun hx => hn ⟨x, hx⟩
  obtain ⟨x, hx, hdx⟩ := nonempty_preirreducible_inter V.isOpen hopen hne hnon
  have heq := (Q484.Local.n9FullChartCutSpectrum j μ e fs k i (Set.range j)
    (Set.Subset.refl _) hV).1 x hx
  intro ha
  have hz : x ∈ R.zeroLocus (U := V) ({a} : Set ↥(R.presheaf.obj (Opposite.op V))) := by
    rw [ha, Scheme.zeroLocus_singleton, Scheme.basicOpen_zero]
    exact fun h => h
  exact (heq.mpr hz).2 hdx
