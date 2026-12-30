import Mathlib.Topology.PartitionOfUnity
namespace Q484.PositiveSection
theorem n6AtlasFiniteOpenWeights :
∀ {X K : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Fintype K]
    (U : K → Set X), (∀ k, IsOpen (U k)) → (∀ x, ∃ k, x ∈ U k) →
    ∃ ρ : K → X → ℝ, (∀ k, Continuous (ρ k)) ∧
      (∀ k x, 0 ≤ ρ k x) ∧ (∀ x, ∑ k, ρ k x = 1) ∧
      (∀ x, ∃ k, 0 < ρ k x) ∧ (∀ k, HasCompactSupport (ρ k)) ∧
      (∀ k, tsupport (ρ k) ⊆ U k) := by
  intro X K _ _ _ _ U ho cover
  have hu : (Set.univ : Set X) ⊆ ⋃ k, U k := by
    intro x _
    exact Set.mem_iUnion.mpr (cover x)
  obtain ⟨w, sub, compact⟩ :=
    PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space
      isCompact_univ U ho (locallyFinite_of_finite U) hu
  refine ⟨fun k x => w k x, fun k => (w k).continuous, w.nonneg, ?_,
    fun x => w.exists_pos (Set.mem_univ x), compact, sub⟩
  intro x
  simpa only [finsum_eq_sum_of_fintype] using w.sum_eq_one (Set.mem_univ x)
end Q484.PositiveSection
