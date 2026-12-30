import Mathlib
import Q484.Projection.Divisor
import N9SpecifiedPrefixPurity
import N9FullChartPrefixWitness

open AlgebraicGeometry Q484.Projection.ProjectiveChart Q484.Local
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem Q484.Local.n9FullChartPrefixPurity :
∀ {I L : Type} [Field L] {B : Scheme.{0}}
    (μ : Quiver.Hom B B) [AlgebraicGeometry.IsFinite μ]
    (e : Quiver.Hom B (Q484.Projection.ProjectiveChart.space I L))
    [AlgebraicGeometry.IsClosedImmersion e]
    (W : Set B) (a : ℕ) (fs : List ↥(Q484.Projection.ProjectiveChart.grading I L 1))
    (Z : Set B),
    letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
    let F : Quiver.Hom B (Q484.Projection.ProjectiveChart.space I L) :=
      CategoryTheory.CategoryStruct.comp μ e
    let cut := fun f : Q484.Projection.ProjectiveChart.grading I L 1 =>
      F ⁻¹' (↑(AlgebraicGeometry.Proj.basicOpen (Q484.Projection.ProjectiveChart.grading I L)
        f.val) : Set (Q484.Projection.ProjectiveChart.space I L))ᶜ
    let V := fun p : List ↥(Q484.Projection.ProjectiveChart.grading I L 1) =>
      p.foldl (fun Y f => Y ∩ cut f) W
    let Pure := fun (Y : Set B) (d : ℕ) =>
      topologicalKrullDim Y = d ∧
      ∀ C ∈ irreducibleComponents Y, topologicalKrullDim C = d
    fs.length ≤ a →
    Z = V fs →
    topologicalKrullDim Z ≤ 0 →
    (W.Nonempty → Pure W a) →
    (∀ (p q : List ↥(Q484.Projection.ProjectiveChart.grading I L 1)) (f : Q484.Projection.ProjectiveChart.grading I L 1),
      fs = p ++ (f :: q) → topologicalKrullDim (V (p ++ [f])) < topologicalKrullDim (V p)) →
    IsClosed W →
    (∀ (p q : List ↥(Q484.Projection.ProjectiveChart.grading I L 1)) (f : Q484.Projection.ProjectiveChart.grading I L 1),
      fs = p ++ (f :: q) →
      ∀ C ∈ irreducibleComponents (V p),
        ∃ (R : Scheme.{0}) (π : Quiver.Hom R (Spec (CommRingCat.of L))) (j : Quiver.Hom R B),
          AlgebraicGeometry.IsIntegral R ∧ LocallyOfFiniteType π ∧
          AlgebraicGeometry.IsClosedImmersion j ∧ Set.range j = (Subtype.val : ↥(V p) → B) '' C) →
    (∀ (p q : List ↥(Q484.Projection.ProjectiveChart.grading I L 1)), fs = p ++ q → (V p).Nonempty → Pure (V p) (a - p.length)) ∧
    (Z.Nonempty → fs.length = a) ∧
    (Z = ∅ → ∀ x : B, x ∈ W → (∀ f ∈ fs, x ∈ cut f) → False) ∧
    (a = 0 → fs = [] ∧ Z = W) := by
  intro I L _ B μ _ e _ W a fs Z F cut V Pure hlen hZ hdim hW hdrop hclosed hparent
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  refine n9SpecifiedPrefixPurity L cut W a fs Z hlen hZ hdim hW hdrop hclosed ?_ ?_
  · intro f _
    exact (Proj.basicOpen (grading I L) f.val).isOpen.isClosed_compl.preimage F.continuous
  intro p q f d hsplit _ C hC D
  obtain ⟨R, π, j, hR, hπ, hj, hrange⟩ := hparent p q f hsplit C hC
  letI : AlgebraicGeometry.IsClosedImmersion j := hj
  let k : Fin fs.length := ⟨p.length, by rw [hsplit, List.length_append, List.length_cons]; omega⟩
  have hk : fs.get k = f := by
    subst fs
    simp [k, List.getElem_append_right]
  rw [← hk]
  intro E hE
  obtain ⟨i, x, hU, hgen, hz⟩ := n9FullChartPrefixWitness j μ e fs k D hrange E hE
  let G : Quiver.Hom R (Q484.Projection.ProjectiveChart.space I L) := CategoryTheory.CategoryStruct.comp j F
  exact ⟨R, π, j, (TopologicalSpace.Opens.map G.base).obj (U L i), x,
    (G.app (U L i)).hom (chartEquiv L i (specialize L i (fs.get k).val)),
    hR, hπ, j.isClosedEmbedding.isEmbedding, hrange, hU, hgen, hz⟩
