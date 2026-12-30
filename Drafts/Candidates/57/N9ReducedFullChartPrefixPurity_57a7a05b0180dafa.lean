import Mathlib
import Q484.Projection.Divisor
import N9FullChartPrefixPurity
import N9ReducedParentImage

open AlgebraicGeometry Q484.Projection.ProjectiveChart Q484.Local
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem Q484.Local.n9ReducedFullChartPrefixPurity :
∀ {I L : Type} [Field L] {B : Scheme.{0}}
    (π : Quiver.Hom B (Spec (CommRingCat.of L))) [LocallyOfFiniteType π]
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
    (∀ (p q : List ↥(Q484.Projection.ProjectiveChart.grading I L 1)), fs = p ++ q → (V p).Nonempty → Pure (V p) (a - p.length)) ∧
    (Z.Nonempty → fs.length = a) ∧
    (Z = ∅ → ∀ x : B, x ∈ W → (∀ f ∈ fs, x ∈ cut f) → False) ∧
    (a = 0 → fs = [] ∧ Z = W) := by
  intro I L _ B π _ μ _ e _ W a fs Z F cut V Pure hlen hZ hdim hW hdrop hclosed
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  refine n9FullChartPrefixPurity μ e W a fs Z hlen hZ hdim hW hdrop hclosed ?_
  intro p q f hsplit C hC
  have hfold : ∀ (l : List ↥(grading I L 1)) (Y : Set B), IsClosed Y →
      IsClosed (l.foldl (fun T g => T ∩ cut g) Y) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons g l ih =>
      intro Y hY
      exact ih _ (hY.inter ((Proj.basicOpen (grading I L) g.val).isOpen.isClosed_compl.preimage F.continuous))
  have hp : IsClosed (V p) := hfold p W hclosed
  have hc := hp.isClosedEmbedding_subtypeVal.isClosedMap C (isClosed_of_mem_irreducibleComponents C hC)
  have hi := (isIrreducible_of_mem_irreducibleComponents hC).image
    (Subtype.val : ↥(V p) → B) continuous_subtype_val.continuousOn
  obtain ⟨_, hint, hj, hr, hft⟩ := n9ReducedParentImage L B π _ hc hi
  exact ⟨_, _, _, hint, hft, hj, hr⟩
