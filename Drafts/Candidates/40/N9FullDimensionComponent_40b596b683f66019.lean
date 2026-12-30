import Mathlib
open TopologicalSpace Topology
set_option maxHeartbeats 4000000 in
theorem Q484.Local.n9FullDimensionComponent :
∀ {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [IrreducibleSpace E]
    (f : E → X) (hf : Topology.IsClosedEmbedding f) (d : ℕ)
    (hlower : (d : WithBot ENat) ≤ topologicalKrullDim E)
    (hupper : topologicalKrullDim X ≤ (d : WithBot ENat)),
    Set.range f ∈ irreducibleComponents X := by
  intro E X _ _ _ f hf d hlower hupper
  have hir : IsIrreducible (Set.range f) := by
    simpa using (IrreducibleSpace.isIrreducible_univ E).image f hf.continuous.continuousOn
  let c : IrreducibleCloseds X :=
    { carrier := Set.range f, isIrreducible' := hir, isClosed' := hf.isClosed_range }
  let g : IrreducibleCloseds E → Set.Iic c := fun s =>
    ⟨IrreducibleCloseds.map f hf.continuous s,
      show closure (f '' (s : Set E)) ⊆ Set.range f from
        closure_minimal (Set.image_subset_range _ _) hf.isClosed_range⟩
  have hg : StrictMono g := by
    intro a b hab
    exact IrreducibleCloseds.map_strictMono_of_isInducing hf.isEmbedding.isInducing hab
  have hd : (d : ENat) ≤ Order.height c := by
    apply WithBot.coe_le_coe.mp
    rw [Order.height_eq_krullDim_Iic]
    exact hlower.trans (Order.krullDim_le_of_strictMono g hg)
  refine ⟨hir, ?_⟩
  intro S hS hs
  let b : IrreducibleCloseds X :=
    { carrier := closure S, isIrreducible' := hS.closure, isClosed' := isClosed_closure }
  have hcb : c ≤ b := hs.trans subset_closure
  have hb : Order.height b ≤ (d : ENat) :=
    WithBot.coe_le_coe.mp ((Order.height_le_krullDim b).trans hupper)
  have hbc : b ≤ c := by
    by_contra h
    have hle : (d : ENat) + 1 ≤ d :=
      (add_le_add hd (le_refl 1)).trans ((Order.height_add_one_le (lt_of_le_not_ge hcb h)).trans hb)
    exact (Nat.not_succ_le_self d) (by exact_mod_cast hle)
  exact subset_closure.trans (show closure S ⊆ Set.range f from hbc)
