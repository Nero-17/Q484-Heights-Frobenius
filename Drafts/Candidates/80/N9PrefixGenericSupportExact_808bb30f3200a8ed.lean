import Mathlib
import Q484.Projection.Divisor
import N9LocalChildDimensionAvoidance
import N9FullDimensionComponent
import N9ReducedParentImage
import N9FullChartPrefixWitness
open AlgebraicGeometry CategoryTheory Topology TopologicalSpace Q484.Local Q484.Projection.ProjectiveChart
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000 in
theorem Q484.Local.n9PrefixGenericSupportExact :
open AlgebraicGeometry Q484.Projection.ProjectiveChart in
∀ {I L : Type} [Field L] {B : Scheme.{0}}
    (π : Quiver.Hom B (Spec (CommRingCat.of L))) [LocallyOfFiniteType π]
    (μ : Quiver.Hom B B) [AlgebraicGeometry.IsFinite μ]
    (e : Quiver.Hom B (space I L)) [IsClosedImmersion e]
    (W : Set B) (a : ℕ) (fs : List ↥(grading I L 1))
    (η : B) (C : ℕ → B → Finset B) (P : ℕ → Finset B),
    letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
    let F := CategoryTheory.CategoryStruct.comp μ e
    let cut := fun f : grading I L 1 => F ⁻¹' (↑(Proj.basicOpen (grading I L) f.val) : Set (space I L))ᶜ
    let V := fun n : ℕ => (fs.take n).foldl (fun Y f => Y ∩ cut f) W
    fs.length ≤ a →
    closure ({η} : Set B) = W →
    topologicalKrullDim W = a →
    P 0 = {η} →
    (∀ i < fs.length, ∀ q, q ∈ P (i+1) ↔ ∃ p ∈ P i, q ∈ C i p) →
    (∀ k : Fin fs.length, ∀ p ∈ P k.val,
      let T := closure ({p} : Set B) ∩ cut (fs.get k)
      (∀ q : B, q ∈ C k.val p ↔ ∃ D ∈ irreducibleComponents ↥T,
        closure ({q} : Set B) = (Subtype.val : ↥T → B) '' D) ∧
      ∀ y : B, y ∈ T ↔ ∃ q ∈ C k.val p, y ∈ closure ({q} : Set B)) →
    (∀ n ≤ fs.length, (V n).Nonempty → topologicalKrullDim (V n) ≤ ↑(a-n)) →
    (∀ n ≤ fs.length, ∀ y : B, y ∈ V n ↔ ∃ p ∈ P n, y ∈ closure ({p} : Set B)) ∧
    (∀ n ≤ fs.length, ∀ q : B, q ∈ P n ↔ ∃ D ∈ irreducibleComponents ↥(V n),
      closure ({q} : Set B) = (Subtype.val : ↥(V n) → B) '' D) ∧
    ∀ k : Fin fs.length, ∀ p ∈ P k.val,
      ¬ closure ({p} : Set B) ⊆ cut (fs.get k) ∧ p ∉ cut (fs.get k) := by
  intro I L _ B π _ μ _ e _ W a fs η C P F cut V hlen hη hw h0 hnext hmem hu
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  have hc : ∀ k : Fin fs.length, IsClosed (cut (fs.get k)) := fun k =>
    (Proj.basicOpen (grading I L) (fs.get k).val).isOpen.isClosed_compl.preimage F.continuous
  have aux := n9LocalChildDimensionAvoidance L cut W a fs η C P hlen hη hw h0 hnext hc
    (fun k => hu (k.val+1) k.isLt) (by
      intro k p hp q hq
      obtain ⟨E,hE,he⟩ := (hmem k p hp).1 q |>.mp hq
      refine ⟨E,hE,he,?_⟩
      have hir : IsIrreducible (closure ({p} : Set B)) := isIrreducible_singleton.closure
      let f := B.fromSpecResidueField hir.genericPoint
      obtain ⟨_,hint,hj,hr,hft⟩ := n9ReducedParentImage L B π _ isClosed_closure hir
      letI : IsClosedImmersion f.imageι := hj
      obtain ⟨i,x,hU,hx,hcut⟩ := n9FullChartPrefixWitness f.imageι μ e fs k _ hr E hE
      exact ⟨f.image, f.imageι ≫ π, f.imageι, _, x, _, hint, hft,
        f.imageι.isClosedEmbedding.toIsEmbedding, hr, hU, hx, hcut⟩)
  have cov : ∀ n ≤ fs.length, ∀ y : B, y ∈ V n ↔ ∃ p ∈ P n, y ∈ closure ({p} : Set B) := by
    intro n
    induction n with
    | zero => intro _ y; simp [V, h0, hη]
    | succ n ih =>
      intro hn y
      let k : Fin fs.length := ⟨n,hn⟩
      have step : V (n+1) = V n ∩ cut (fs.get k) := by
        unfold V
        rw [List.take_succ_eq_append_getElem k.isLt, List.foldl_append]
        rfl
      rw [step]
      constructor
      · intro h
        obtain ⟨p,hp,hy⟩ := (ih (by omega) y).mp h.1
        obtain ⟨q,hq,hz⟩ := ((hmem k p hp).2 y).mp ⟨hy,h.2⟩
        exact ⟨q,(hnext n hn q).mpr ⟨p,hp,hq⟩,hz⟩
      · rintro ⟨q,hq,hy⟩
        rw [← step]
        exact (aux.1 (n+1) hn q hq).1 hy
  refine ⟨cov, ?_, aux.2⟩
  intro n hn
  have forward : ∀ q ∈ P n, ∃ D ∈ irreducibleComponents ↥(V n),
      closure ({q} : Set B) = (Subtype.val : ↥(V n) → B) '' D := by
    intro q hq
    obtain ⟨hs,hd⟩ := aux.1 n hn q hq
    letI : IrreducibleSpace ↥(closure ({q} : Set B)) :=
      isIrreducible_iff_irreducibleSpace.mp isIrreducible_singleton.closure
    have hf := IsClosedEmbedding.inclusion hs (isClosed_closure.preimage continuous_subtype_val)
    refine ⟨_, n9FullDimensionComponent _ hf (a-n) hd
      (hu n hn ⟨q, hs (subset_closure (Set.mem_singleton q))⟩), ?_⟩
    ext y
    constructor
    · intro hy
      exact ⟨_, ⟨⟨y,hy⟩,rfl⟩,rfl⟩
    · rintro ⟨_,⟨z,rfl⟩,rfl⟩
      exact z.property
  intro q
  refine ⟨forward q, ?_⟩
  rintro ⟨D,hD,hd⟩
  have hq : q ∈ closure ({q} : Set B) := subset_closure (Set.mem_singleton q)
  have hv : q ∈ V n := by
    rw [hd] at hq
    obtain ⟨z,_,hz⟩ := hq
    exact hz ▸ z.property
  obtain ⟨p,hp,hqp⟩ := (cov n hn q).mp hv
  obtain ⟨E,hE,he⟩ := forward p hp
  have sub : closure ({q} : Set B) ⊆ closure ({p} : Set B) :=
    closure_minimal (Set.singleton_subset_iff.mpr hqp) isClosed_closure
  rw [hd,he] at sub
  have hde : D ⊆ E := by
    intro z hz
    obtain ⟨w,hw',hwz⟩ := sub ⟨z,hz,rfl⟩
    exact (Subtype.ext hwz : w = z) ▸ hw'
  have hpq : p ∈ closure ({q} : Set B) := by
    rw [hd, Set.Subset.antisymm hde (hD.2 hE.1 hde), ← he]
    exact subset_closure (Set.mem_singleton p)
  have h : p = q := ((specializes_iff_mem_closure.mpr hqp).antisymm
    (specializes_iff_mem_closure.mpr hpq)).eq
  exact h ▸ hp
