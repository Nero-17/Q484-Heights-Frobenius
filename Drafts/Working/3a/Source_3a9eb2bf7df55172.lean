import Mathlib
namespace Q484.PackSeven
open Filter Topology

theorem bench18_B28 {α K : Type*} [NormedField K] [IsUltrametricDist K]
    (f : α → K) (hf : Summable f) (s : Finset α) (R : ℝ) (hR : 0 ≤ R)
    (hsmall : ∀ i ∉ s, ‖f i‖ ≤ R) :
    ‖(∑' i, f i) - ∑ i ∈ s, f i‖ ≤ R := by
  classical
  apply le_of_tendsto ((hf.hasSum.sub_const (∑ i ∈ s, f i)).norm)
  filter_upwards [Filter.eventually_ge_atTop s] with t ht
  change ‖(∑ i ∈ t, f i) - ∑ i ∈ s, f i‖ ≤ R
  rw [← Finset.sum_sdiff ht, add_sub_cancel_right]
  have aux : ∀ u : Finset α, (∀ i ∈ u, ‖f i‖ ≤ R) → ‖∑ i ∈ u, f i‖ ≤ R := by
    intro u
    induction u using Finset.induction_on with
    | empty => simpa using hR
    | @insert i u hi ih =>
      intro hu
      rw [Finset.sum_insert hi]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hu i (Finset.mem_insert_self _ _)) (ih fun j hj => hu j (Finset.mem_insert_of_mem hj)))
  exact aux _ fun i hi => hsmall i (Finset.mem_sdiff.mp hi).2
end Q484.PackSeven
