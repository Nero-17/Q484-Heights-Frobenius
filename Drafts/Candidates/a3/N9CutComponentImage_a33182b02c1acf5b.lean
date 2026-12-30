import Mathlib

open Topology TopologicalSpace

theorem Q484.Local.n9CutComponentImage : ∀ {Y : Type} [TopologicalSpace Y] (R H : Set Y)
    (_hR : IsClosed R) (_hH : IsClosed H)
    (D : Set ↥(R ∩ H : Set Y))
    (_hD : D ∈ irreducibleComponents ↥(R ∩ H : Set Y)),
    let j : ↥(R ∩ H : Set Y) → Y := Subtype.val
    let E := j '' D
    IsClosed E ∧ IsIrreducible E ∧ E ⊆ R ∩ H ∧
    topologicalKrullDim E = topologicalKrullDim D ∧
    j ⁻¹' E = D ∧
    (∀ x : Y, x ∈ E ↔ ∃ hx : x ∈ R ∩ H, (⟨x, hx⟩ : ↥(R ∩ H : Set Y)) ∈ D) := by
  intro Y inst R H hR hH D hD j E
  have emb : IsEmbedding j := IsEmbedding.subtypeVal
  have eq : j ⁻¹' E = D := Set.preimage_image_eq D emb.injective
  refine ⟨(hR.inter hH).isClosedMap_subtype_val D
      (isClosed_of_mem_irreducibleComponents _ hD),
    hD.1.image j emb.continuous.continuousOn, ?_, ?_, eq, ?_⟩
  · rintro _ ⟨z, _, rfl⟩
    exact z.property
  · let e := emb.homeomorphImage D
    exact (IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph).symm
  · intro x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, hz⟩
    · rintro ⟨hx, hmem⟩
      exact ⟨⟨x, hx⟩, hmem, rfl⟩
