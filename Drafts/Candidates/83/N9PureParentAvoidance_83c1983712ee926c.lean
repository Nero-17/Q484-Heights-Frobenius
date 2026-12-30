import Mathlib

theorem Q484.Local.n9PureParentAvoidance :
∀ {X H : Type} [TopologicalSpace X] (cut : H → Set X) (W : Set X)
    (fs p q : List H) (f : H) (d : ℕ),
    let V := fun s : List H => s.foldl (fun Y g => Y ∩ cut g) W
    fs = p ++ (f :: q) →
    IsClosed (cut f) →
    (topologicalKrullDim (V p) = ↑(d + 1) ∧
      ∀ C ∈ irreducibleComponents (V p), topologicalKrullDim C = ↑(d + 1)) →
    topologicalKrullDim (V (p ++ [f])) < topologicalKrullDim (V p) →
    ∀ C ∈ irreducibleComponents (V p),
      ¬ ((Subtype.val : V p → X) '' C ⊆ cut f) ∧
      ∀ η : X, closure ({η} : Set X) = (Subtype.val : V p → X) '' C → η ∉ cut f := by
  intro X H _ cut W fs p q f d V _ hc hpure hdrop C hC
  have hnot : ¬ ((Subtype.val : V p → X) '' C ⊆ cut f) := by
    intro hsub
    have hi : (Subtype.val : V p → X) '' C ⊆ V (p ++ [f]) := by
      change _ ⊆ List.foldl (fun Y g => Y ∩ cut g) W (p ++ [f])
      rw [List.foldl_append]
      intro x hx
      refine ⟨?_, hsub hx⟩
      obtain ⟨y, _, rfl⟩ := hx
      exact y.property
    have hle := (Topology.IsEmbedding.subtypeVal.homeomorphImage C).isInducing.topologicalKrullDim_le.trans
      (Topology.IsEmbedding.inclusion hi).isInducing.topologicalKrullDim_le
    exact (not_le_of_gt hdrop) ((hpure.1.trans (hpure.2 C hC).symm).le.trans hle)
  refine ⟨hnot, ?_⟩
  intro η hη hmem
  apply hnot
  rw [← hη]
  exact closure_minimal (Set.singleton_subset_iff.mpr hmem) hc
