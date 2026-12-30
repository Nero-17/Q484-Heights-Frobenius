import Mathlib

theorem Q484.Local.n9CutComponentAmbientMax : ∀ {Y : Type} [TopologicalSpace Y] (T : Set Y) (C : Set ↥T)
    (hC : C ∈ irreducibleComponents ↥T),
    let D := (Subtype.val : ↥T → Y) '' C
    ∀ S : Set Y, IsIrreducible S → D ⊆ S → S ⊆ T → S ⊆ D := by
  intro Y inst T C hC D S hS hDS hST
  let f : ↥S → ↥T := fun z => ⟨z.val, hST z.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  letI : IrreducibleSpace ↥S := Subtype.irreducibleSpace hS
  have hirr : IsIrreducible (f '' Set.univ) :=
    (IrreducibleSpace.isIrreducible_univ ↥S : IsIrreducible (Set.univ : Set ↥S)).image f hf.continuousOn
  have hsub : C ⊆ f '' Set.univ := by
    intro c hc
    exact ⟨⟨c.val, hDS ⟨c, hc, rfl⟩⟩, Set.mem_univ _, Subtype.ext rfl⟩
  have hback : f '' Set.univ ⊆ C := hC.2 hirr hsub
  intro y hy
  exact ⟨f ⟨y, hy⟩, hback ⟨⟨y, hy⟩, Set.mem_univ _, rfl⟩, rfl⟩
