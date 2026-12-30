import Mathlib
import N9CommonSliceWeightRecursion
import N9PrefixGenericSupportExact
import N9ActualProductMilneTerminal
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Projection.ProjectiveChart
open scoped Classical ENat
theorem Q484.Local.n9ActualPrefixSupportAvoidance :
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Projection.ProjectiveChart in
open scoped Classical ENat in
∀ {I K L : Type} [Field K] [Field L] (A : AbelianVariety K)
    (s : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)) (k N : ℕ)
    (hM : A.MilneFiniteFlat) (hN : 0 < N),
    let B := n9FWActualAbelian A s k
    ∀ [LocallyOfFiniteType B.variety.hom]
      (e : B.variety.left ⟶ space I L) [IsClosedImmersion e]
      (fs : List ↥(grading I L 1)),
      letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
      let F := (B.multiplication (N : ℤ)).left ≫ e
      let cut := fun f : grading I L 1 =>
        F ⁻¹' (↑(Proj.basicOpen (grading I L) f.val) : Set (space I L))ᶜ
      ∀ [TopologicalSpace.NoetherianSpace B.variety.left]
        (W : Set B.variety.left) (hw : IsClosed W) (hi : IsIrreducible W) (a : ℕ),
        let V := fun n : ℕ => (fs.take n).foldl (fun Y f => Y ∩ cut f) W
        fs.length ≤ a → topologicalKrullDim W = a →
        (∀ n ≤ fs.length, (V n).Nonempty → topologicalKrullDim (V n) ≤ ↑(a-n)) →
        let «η» := hi.genericPoint
        closure ({«η»} : Set B.variety.left) = W ∧
        ∃ (C : ℕ → B.variety.left → Finset B.variety.left) (P : ℕ → Finset B.variety.left),
          P 0 = {«η»} ∧
          (∀ i, fs.length ≤ i → ∀ p, C i p = ∅) ∧
          (∀ i, P (i+1) = (P i).biUnion (C i)) ∧
          (∀ i < fs.length, ∀ q, q ∈ P (i+1) ↔ ∃ p ∈ P i, q ∈ C i p) ∧
          (∀ i, ∀ h : i < fs.length, ∀ p,
            let T := closure ({p} : Set B.variety.left) ∩ cut (fs.get ⟨i,h⟩)
            (∀ q : B.variety.left, q ∈ C i p ↔ ∃ D ∈ irreducibleComponents ↥T,
              closure ({q} : Set B.variety.left) = (Subtype.val : ↥T → B.variety.left) '' D) ∧
            ∀ y : B.variety.left, y ∈ T ↔ ∃ q ∈ C i p, y ∈ closure ({q} : Set B.variety.left)) ∧
          ((∀ n ≤ fs.length, ∀ y : B.variety.left, y ∈ V n ↔ ∃ p ∈ P n, y ∈ closure ({p} : Set B.variety.left)) ∧
        (∀ n ≤ fs.length, ∀ q : B.variety.left, q ∈ P n ↔ ∃ D ∈ irreducibleComponents ↥(V n),
          closure ({q} : Set B.variety.left) = (Subtype.val : ↥(V n) → B.variety.left) '' D) ∧
        ∀ k : Fin fs.length, ∀ p ∈ P k.val,
          ¬ closure ({p} : Set B.variety.left) ⊆ cut (fs.get k) ∧ p ∉ cut (fs.get k)) ∧
          ∀ (l : ℕ → B.variety.left → B.variety.left → ℕ),
            (∀ i < fs.length, ∀ p ∈ P i, ∀ q, q ∈ C i p ↔ 0 < l i p q) →
            ∃ m : ℕ → B.variety.left → ℕ,
              m 0 = (fun q => if q = «η» then 1 else 0) ∧ m 0 «η» = 1 ∧
              (∀ i ≤ fs.length, ∀ q, q ∈ P i ↔ 0 < m i q) ∧
              (∀ i < fs.length, ∀ q, m (i+1) q = ∑ p ∈ P i, m i p * l i p q) ∧
              (∀ i, ∀ h : i < fs.length, ∀ p ∈ P i, ∀ y,
                y ∈ closure ({p} : Set B.variety.left) ∩ cut (fs.get ⟨i,h⟩) ↔
                  ∃ q, 0 < l i p q ∧ y ∈ closure ({q} : Set B.variety.left)) ∧
              (∀ i < fs.length, ∀ q, q ∉ P (i+1) → m (i+1) q = 0) := by
  intro I K L _ _ A s k N hM hN B hft e he fs F cut hnoeth W hw hi a V hlen hdim hupper
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  haveI : AlgebraicGeometry.IsFinite (B.multiplication (N : ℤ)).left :=
    (n9ActualProductMilneTerminal A s k N hM hN).2.2
  have hc : ∀ r : Fin fs.length, IsClosed (cut (fs.get r)) := by
    intro r
    exact (Proj.basicOpen (grading I L) (fs.get r).val).isOpen.isClosed_compl.preimage F.continuous
  obtain ⟨hgen, C, P, hzero, hend, hnext, hchildren, hgeom, hweights⟩ :=
    n9CommonSliceWeightRecursion W hw hi fs cut hc
  refine ⟨hgen, C, P, hzero, hend, hnext, hchildren, hgeom, ?_, hweights⟩
  exact n9PrefixGenericSupportExact B.variety.hom (B.multiplication (N : ℤ)).left e
    W a fs hi.genericPoint C P hlen hgen hdim hzero hchildren
    (fun r p _ => hgeom r.val r.isLt p) hupper
