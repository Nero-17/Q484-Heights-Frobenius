import Mathlib
import N9SpecifiedSliceDimension
import N9AwayDimensionLower
import N9IntegralAffineParentDimension
import N9ParentSliceDimensionTransfer
import N9PurePrefixDimension
import N9ChartComponentPrime
import N9CutComponentAmbientMax
import N9CutComponentImage

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace
namespace Q484.Local
theorem n9SpecifiedPrefixPurity :
∀ (K : Type) [Field K] {X H : Type} [TopologicalSpace X] (cut : H → Set X) (W : Set X) (a : ℕ)
    (fs : List H) (Z : Set X),
    let V := fun p : List H => p.foldl (fun Y f => Y ∩ cut f) W
    let Pure := fun (Y : Set X) (d : ℕ) =>
      topologicalKrullDim Y = d ∧
      ∀ C ∈ irreducibleComponents Y, topologicalKrullDim C = d
    fs.length ≤ a →
    Z = V fs →
    topologicalKrullDim Z ≤ 0 →
    (W.Nonempty → Pure W a) →
    (∀ (p q : List H) (f : H), fs = p ++ (f :: q) →
      topologicalKrullDim (V (p ++ [f])) < topologicalKrullDim (V p)) →
    IsClosed W →
    (∀ f ∈ fs, IsClosed (cut f)) →
    (∀ (p q : List H) (f : H) (d : ℕ), fs = p ++ (f :: q) →
      Pure (V p) (d + 1) →
      ∀ C ∈ irreducibleComponents (V p),
        let R := (Subtype.val : ↥(V p) → X) '' C
        ∀ E ∈ irreducibleComponents ↥(R ∩ cut f : Set X),
          ∃ (B : Scheme.{0}) (π : Quiver.Hom B (Spec (CommRingCat.of K)))
            (j : ↥B → X) (U : B.Opens) (x : ↥U)
            (r : ↥(B.presheaf.obj (Opposite.op U))),
            AlgebraicGeometry.IsIntegral B ∧ LocallyOfFiniteType π ∧
            Topology.IsEmbedding j ∧ Set.range j = R ∧ IsAffineOpen U ∧
            closure ({j x.val} : Set X) =
              (Subtype.val : ↥(R ∩ cut f : Set X) → X) '' E ∧
            ∀ y : ↥B, y ∈ U → (j y ∈ R ∩ cut f ↔
              y ∈ B.zeroLocus ({r} : Set ↥(B.presheaf.obj (Opposite.op U))))) →
    (∀ (p q : List H), fs = p ++ q → (V p).Nonempty → Pure (V p) (a - p.length)) ∧
    (Z.Nonempty → fs.length = a) ∧
    (Z = ∅ → ∀ x : X, x ∈ W → (∀ f ∈ fs, x ∈ cut f) → False) ∧
    (a = 0 → fs = [] ∧ Z = W) := by
  intro K _ X H _ cut W a fs Z V Pure len hz dz initial drop hw hc charts
  refine n9PurePrefixDimension cut W a fs Z len hz dz initial drop ?_
  intro p q f d hs hp _
  have step : V (p ++ [f]) = V p ∩ cut f := by simp [V, List.foldl_append]
  change ∀ D ∈ irreducibleComponents (V (p ++ [f])), (d : WithBot ENat) ≤ topologicalKrullDim D
  rw [step]
  intro D hD
  refine (n9ParentSliceDimensionTransfer (V p) (cut f) d ?_ D hD).2
  intro C hC E hE
  let R := (Subtype.val : ↥(V p) → X) '' C
  obtain ⟨B, π, j, U, x, r, hB, hπ, hj, hrange, hU, hx, hcut⟩ :=
    charts p q f d hs hp C hC E hE
  have hfold : ∀ (l : List H) (S : Set X), IsClosed S → (∀ g ∈ l, IsClosed (cut g)) →
      IsClosed (l.foldl (fun Y g => Y ∩ cut g) S) := by
    intro l
    induction l with
    | nil => intro S hS _; exact hS
    | cons g l ih =>
      intro S hS h
      exact ih _ (hS.inter (h g (by simp))) (fun z hz => h z (by simp [hz]))
  have hV : IsClosed (V p) := hfold p W hw (fun g hg => hc g (by rw [hs]; simp [hg]))
  have hR : IsClosed R := hV.isClosedMap_subtype_val C (isClosed_of_mem_irreducibleComponents _ hC)
  have hf : IsClosed (cut f) := hc f (by rw [hs]; simp)
  have him := n9CutComponentImage R (cut f) hR hf E hE
  have ht := n9ChartComponentPrime j hj (R ∩ cut f) _ (hR.inter hf) him.2.2.1
    (n9CutComponentAmbientMax _ E hE) hU x hx r hcut
  let A := Γ(B, U)
  letI : IsDomain A := @AlgebraicGeometry.IsIntegral.component_integral B hB U ⟨x⟩
  have htop : U ≤ π ⁻¹ᵁ ⊤ := by simp
  let g := (π.appLE ⊤ U htop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
  letI : Algebra K A := g.toAlgebra
  have hft : g.FiniteType :=
    (π.finiteType_appLE (isAffineOpen_top _) hU htop).comp
      (RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv.surjective)
  letI : Algebra.FiniteType K A := hft
  let φ : PrimeSpectrum A → X := fun z => j (hU.fromSpec z)
  have hφ : IsEmbedding φ := hj.comp hU.fromSpec.isOpenEmbedding.isEmbedding
  refine n9SpecifiedSliceDimension K A R (cut f) hR hf E hE φ hφ r (hU.primeIdealOf x) d
    ht.2.1 ht.2.2 ?_
  intro f₀ hf₀
  refine le_trans ?_ (@n9AwayDimensionLower K A _ _ _ _ _ (hU.primeIdealOf x).asIdeal
    (hU.primeIdealOf x).isPrime f₀ hf₀)
  have hdim : topologicalKrullDim B = ringKrullDim A :=
    (n9IntegralAffineParentDimension K B π U hU x).2
  have hval : IsEmbedding (Subtype.val : ↥(V p) → X) := IsEmbedding.subtypeVal
  let hcim := hval.homeomorphImage C
  have hCR : topologicalKrullDim C = topologicalKrullDim R :=
    IsHomeomorph.topologicalKrullDim_eq hcim hcim.isHomeomorph
  have hBR : topologicalKrullDim B = topologicalKrullDim (Set.range j) :=
    IsHomeomorph.topologicalKrullDim_eq hj.toHomeomorph hj.toHomeomorph.isHomeomorph
  rw [hrange] at hBR
  rw [← hdim, hBR, ← hCR, hp.2 C hC]
  simp
end Q484.Local
