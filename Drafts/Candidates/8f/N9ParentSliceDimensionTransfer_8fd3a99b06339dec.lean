import Mathlib

theorem Q484.Local.n9ParentSliceDimensionTransfer :
∀ {X : Type} [TopologicalSpace X] (W H : Set X) (d : ℕ)
    (hlower : ∀ C ∈ irreducibleComponents ↥W,
      ∀ E ∈ irreducibleComponents ↥(((Subtype.val : ↥W → X) '' C) ∩ H : Set X),
        (d : WithBot ENat) ≤ topologicalKrullDim E)
    (D : Set ↥(W ∩ H : Set X)) (hD : D ∈ irreducibleComponents ↥(W ∩ H : Set X)),
    (∃ C ∈ irreducibleComponents ↥W,
      ∃ E ∈ irreducibleComponents ↥(((Subtype.val : ↥W → X) '' C) ∩ H : Set X),
        (Subtype.val : ↥(((Subtype.val : ↥W → X) '' C) ∩ H : Set X) → X) '' E =
          (Subtype.val : ↥(W ∩ H : Set X) → X) '' D) ∧
    (d : WithBot ENat) ≤ topologicalKrullDim D := by
  intro X _ W H d hlower D hD
  have hw : W ∩ H ⊆ W := Set.inter_subset_left
  obtain ⟨C, hC, hDC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
    (hD.1.image (Set.inclusion hw) (continuous_inclusion hw).continuousOn)
  let T : Set X := (Subtype.val : ↥W → X) '' C ∩ H
  have ht : T ⊆ W ∩ H := by
    rintro x ⟨⟨y, _, rfl⟩, hy⟩
    exact ⟨y.property, hy⟩
  have hx (x : ↥D) : x.val.val ∈ T :=
    ⟨⟨Set.inclusion hw x.val, hDC ⟨x.val, x.property, rfl⟩, rfl⟩, x.val.property.2⟩
  let j : ↥D → ↥T := fun x => ⟨x.val.val, hx x⟩
  have hj : Continuous j :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk hx
  letI : IrreducibleSpace ↥D := isIrreducible_iff_irreducibleSpace.mp hD.1
  obtain ⟨E, hE, hjE⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
    ((IrreducibleSpace.isIrreducible_univ ↥D).image j hj.continuousOn)
  have hsub : D ⊆ Set.inclusion ht '' E := by
    intro x h
    exact ⟨j ⟨x, h⟩, hjE ⟨⟨x, h⟩, Set.mem_univ _, rfl⟩, rfl⟩
  have heq : Set.inclusion ht '' E = D :=
    Set.Subset.antisymm (hD.2 (hE.1.image _ (continuous_inclusion ht).continuousOn) hsub) hsub
  constructor
  · refine ⟨C, hC, E, hE, ?_⟩
    rw [← heq, Set.image_image]
    rfl
  · have hle := ((Topology.IsEmbedding.inclusion ht).homeomorphImage E).isInducing.topologicalKrullDim_le
    rw [heq] at hle
    exact (hlower C hC E hE).trans hle
