import N9IntrinsicParentAndZeroCycles
import N9ZeroSchemeChildExhaustion

open CategoryTheory AlgebraicGeometry Function.locallyFinsuppWithin
open scoped Classical ENat
theorem Q484.Local.n9IntrinsicLayerFromChartLengths
    {Z R B : Scheme.{0}} (t : Z ⟶ R) [IsClosedImmersion t]
    (j : R ⟶ B) [IsClosedImmersion j] (p : B)
    (hY : Set.range j = closure ({p} : Set B)) (cut : Set B)
    (ht : Set.range t = Set.preimage j cut)
    (C : Finset B)
    (hmem : ∀ q : B, q ∈ C ↔ ∃ D ∈ irreducibleComponents ↥(closure ({p} : Set B) ∩ cut),
      closure ({q} : Set B) = Set.image (Subtype.val : ↥(closure ({p} : Set B) ∩ cut) → B) D)
    (z : ↥C → Z) (x : ↥C → R) (hzx : ∀ q, t (z q) = x q)
    (hx : ∀ q, j (x q) = q.val)
    (l : B → ℕ) (hl : ∀ q : ↥C,
      (Module.length ↥(Z.presheaf.stalk (z q)) ↥(Z.presheaf.stalk (z q))).toNat = l q.val)
    (pairing : AlgebraicCycle B ℕ →+ ℤ) :
    ∃ u : R, j u = p ∧
    let wR := fun x : R => topologicalKrullDim ↥(closure ({x} : Set R))
    let wB := fun x : B => topologicalKrullDim ↥(closure ({x} : Set B))
    let wZ := fun x : Z => topologicalKrullDim ↥(closure ({x} : Set Z))
    let D := (∑ q : ↥C, single q.val (l q.val) : AlgebraicCycle B ℕ)
    let H := {w : Z // closure ({w} : Set Z) ∈ irreducibleComponents Z}
    pairing (AlgebraicCycle.map j wR wB (single u 1)) = pairing (single p 1) ∧
    ∃ inst : Fintype H,
      letI := inst
      let fundamental : AlgebraicCycle Z ℕ := ∑ w : H, single w.val
        (Module.length ↥(Z.presheaf.stalk w.val) ↥(Z.presheaf.stalk w.val)).toNat
      AlgebraicCycle.map (t ≫ j) wZ wB fundamental = D ∧
        pairing (AlgebraicCycle.map (t ≫ j) wZ wB fundamental) = pairing D := by
  obtain ⟨u, hu⟩ : p ∈ Set.range j := hY.symm ▸ subset_closure (Set.mem_singleton p)
  refine ⟨u, hu, ?_⟩
  let T := closure ({p} : Set B) ∩ cut
  have hr : Set.range (fun w : Z => j (t w)) = T := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨hY ▸ (show j (t w) ∈ Set.range j from ⟨t w, rfl⟩),
        show t w ∈ Set.preimage j cut from ht ▸ (show t w ∈ Set.range t from ⟨w, rfl⟩)⟩
    · rintro ⟨hy, hc⟩
      rw [← hY] at hy
      obtain ⟨v, rfl⟩ := hy
      obtain ⟨w, hw⟩ : v ∈ Set.range t := ht.symm ▸ (show v ∈ Set.preimage j cut from hc)
      exact ⟨w, congrArg (fun a : R => j a) hw⟩
  have hT : IsClosed T := hr ▸ (j.isClosedEmbedding.comp t.isClosedEmbedding).isClosed_range
  have hz (q : ↥C) : j (t (z q)) = q.val := by rw [hzx, hx]
  have hcover (y : B) : y ∈ T ↔ ∃ q ∈ C, y ∈ closure ({q} : Set B) := by
    constructor
    · intro hy
      let v : ↥T := ⟨y, hy⟩
      let D := irreducibleComponent v
      have hd : D ∈ irreducibleComponents ↥T := irreducibleComponent_mem_irreducibleComponents v
      have hi : IsIrreducible ((Subtype.val : ↥T → B) '' D) :=
        hd.1.image _ continuous_subtype_val.continuousOn
      have he := hi.closure_genericPoint (hT.isClosedMap_subtype_val _
        (isClosed_of_mem_irreducibleComponents _ hd))
      refine ⟨hi.genericPoint, (hmem _).mpr ⟨D, hd, he⟩, ?_⟩
      rw [he]
      exact ⟨v, mem_irreducibleComponent, rfl⟩
    · rintro ⟨q,hq,hy⟩
      obtain ⟨D, _, he⟩ := (hmem q).mp hq
      rw [he] at hy
      obtain ⟨v, _, rfl⟩ := hy
      exact v.property
  exact Q484.Local.n9IntrinsicParentAndZeroCycles t j p u hu C z hz
    (Q484.Local.n9ZeroSchemeChildExhaustion t j T C z hr hz hmem hcover) l hl pairing
