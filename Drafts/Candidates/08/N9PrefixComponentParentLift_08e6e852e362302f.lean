import Mathlib

theorem Q484.Local.n9PrefixComponentParentLift : ∀ {Y Z ι I : Type} [TopologicalSpace Y] [QuasiSober Y]
    (W H D : Set Y) (hc : IsClosed D) (hirr : IsIrreducible D)
    (hD : D ⊆ W ∩ H)
    (P : Finset ι) (A : ι → Set Y)
    (hcover : ∀ y ∈ W, ∃ r ∈ P, y ∈ A r)
    (hclosed : ∀ r ∈ P, IsClosed (A r))
    (F : Y → Z) (U : I → Set Z) (hU : ∀ z, ∃ i, z ∈ U i),
    ∃ (η : Y) (i : I), closure ({η} : Set Y) = D ∧ η ∈ D ∧ F η ∈ U i ∧
      (∃ r ∈ P, η ∈ A r) ∧
      (∀ r ∈ P, (η ∈ A r ↔ D ⊆ A r)) ∧
      ∀ (r : ι), r ∈ P → η ∈ A r →
        ∀ (X : Type) (j : X → Y), Set.range j = A r →
          ∃ x : ↥((F ∘ j) ⁻¹' U i), j x.val = η ∧ closure ({j x.val} : Set Y) = D := by
  intro Y Z ι I _ _ W H D hc hirr hD P A hcover hclosed F U hU
  let η := hirr.genericPoint
  have hη : closure ({η} : Set Y) = D := hirr.closure_genericPoint hc
  have hm : η ∈ D := hη ▸ subset_closure (Set.mem_singleton η)
  obtain ⟨i, hi⟩ := hU (F η)
  refine ⟨η, i, hη, hm, hi, hcover η (hD hm).1, ?_, ?_⟩
  · intro r hr
    refine ⟨fun h => ?_, fun h => h hm⟩
    rw [← hη]
    exact closure_minimal (Set.singleton_subset_iff.mpr h) (hclosed r hr)
  · intro r _ hr X j hj
    have hmem : η ∈ Set.range j := hj.symm ▸ hr
    obtain ⟨y, hy⟩ := hmem
    have hv : y ∈ (F ∘ j) ⁻¹' U i := by
      change F (j y) ∈ U i
      rw [hy]
      exact hi
    refine ⟨⟨y, hv⟩, hy, ?_⟩
    change closure ({j y} : Set Y) = D
    rw [hy]
    exact hη
