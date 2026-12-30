import Mathlib

theorem Q484.Local.n9IncidentParentMembership :
∀ {Y : Type} [TopologicalSpace Y] [T0Space Y]
    (Z T : Set Y) (hTZ : T ⊆ Z) (η : Y) (hη : η ∈ T)
    (hmax : ∀ S : Set Y, IsIrreducible S → closure ({η} : Set Y) ⊆ S →
      S ⊆ Z → S ⊆ closure ({η} : Set Y))
    (C : Finset Y)
    (hmem : ∀ q : Y, q ∈ C ↔ ∃ D ∈ irreducibleComponents ↥T,
      closure ({q} : Set Y) = (Subtype.val : ↥T → Y) '' D)
    (hcover : ∀ y : Y, y ∈ T ↔ ∃ q ∈ C, y ∈ closure ({q} : Set Y)),
    η ∈ C ∧ ∃ D ∈ irreducibleComponents ↥T,
      closure ({η} : Set Y) = (Subtype.val : ↥T → Y) '' D := by
  intro Y _ _ Z T hTZ η hη hmax C hmem hcover
  obtain ⟨q, hq, hηq⟩ := (hcover η).mp hη
  obtain ⟨D, hD, heq⟩ := (hmem q).mp hq
  have hsub : closure ({η} : Set Y) ⊆ closure ({q} : Set Y) :=
    closure_minimal (Set.singleton_subset_iff.mpr hηq) isClosed_closure
  have hqZ : closure ({q} : Set Y) ⊆ Z := by
    rw [heq]
    rintro y ⟨z, _, rfl⟩
    exact hTZ z.property
  have he := Set.Subset.antisymm hsub
    (hmax _ isIrreducible_singleton.closure hsub hqZ)
  exact ⟨(hmem η).mpr ⟨D, hD, he.trans heq⟩, D, hD, he.trans heq⟩
