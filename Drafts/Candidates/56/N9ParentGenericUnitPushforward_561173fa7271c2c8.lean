import N9ClosedImmersionCyclePushforward

open CategoryTheory AlgebraicGeometry Function.locallyFinsuppWithin
open scoped Classical

theorem Q484.Local.n9ParentGenericUnitPushforward
    {R B : Scheme.{0}} (j : R ⟶ B) [IsClosedImmersion j] (p : B)
    (hrange : Set.range (fun x : R => j x) = closure ({p} : Set B)) :
    ∃! u : R, j u = p ∧ closure ({u} : Set R) = Set.univ ∧
      AlgebraicCycle.map j
        (fun x : R => topologicalKrullDim ↥(closure ({x} : Set R)))
        (fun y : B => topologicalKrullDim ↥(closure ({y} : Set B)))
        (single u 1 : AlgebraicCycle R ℕ) = single p 1 := by
  have emb : Topology.IsClosedEmbedding (fun x : R => j x) := j.isClosedEmbedding
  obtain ⟨u, hu⟩ := hrange.ge (subset_closure (Set.mem_singleton p))
  change j u = p at hu
  refine ⟨u, ⟨hu, ?_, ?_⟩, fun v hv => emb.injective (hv.1.trans hu.symm)⟩
  · have h : closure ({p} : Set B) ⊆
        (fun x : R => j x) '' closure ({u} : Set R) := by
      apply closure_minimal _ (emb.isClosedMap _ isClosed_closure)
      exact Set.singleton_subset_iff.mpr ⟨u, subset_closure (Set.mem_singleton u), hu⟩
    apply Set.eq_univ_of_forall
    intro v
    obtain ⟨x, hx, he⟩ := h (hrange.le ⟨v, rfl⟩)
    exact emb.injective he ▸ hx
  · have h := (Q484.Local.n9ClosedImmersionCyclePushforward j).2
      ({p} : Finset B) (fun _ => u) (fun _ => 1)
    simpa [hu] using h
