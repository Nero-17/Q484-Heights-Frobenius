import Q484.Stopping.ComplementProbability
import Q484.Stopping.Stability

namespace Q484.Stopping
open scoped Classical
open Finset
set_option maxHeartbeats 1800000

theorem u10_average_graphs {G I : Type} [Fintype I] [DecidableEq I]
    {K V : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)] [∀ i, Finite (V i)]
    [∀ i, FiniteDimensional (K i) (V i)]
    (W B : ∀ i, Submodule (K i) (V i)) [∀ i, Fintype (B i →ₗ[K i] W i)]
    (h : ∀ i, IsCompl (W i) (B i)) (γ : G → ∀ i, V i ≃ₗ[K i] V i)
    (s : Finset G) (t : Finset I) (ht : t.Nonempty)
    (move : ∀ i ∈ t, s.card ≤ 2 * (s.filter fun g =>
      (W i).map (γ g i).toLinearMap ≠ W i).card)
    {r k : ℕ} {b x c a D : ℝ} (size : 4 * (r*k) ≤ t.card)
    (low : ∀ i ∈ t, b ≤ 1 / (Fintype.card (K i) : ℝ))
    (h0 : 0 ≤ x) (h1 : x ≤ 1) (hx : x ≤ k * b)
    (budget : c * D ^ (-a / 2) ≤ (x / 2) ^ r) :
    let moved := fun g => t.filter fun i => (W i).map (γ g i).toLinearMap ≠ W i
    let choices := (univ : Finset (∀ i, B i →ₗ[K i] W i))
    ∃ z ∈ choices, s.card * successThreshold c a D choices.card ≤
      3 * (choices.card * (s.filter fun g =>
        r ≤ ((moved g).filter fun i => ∃ v : W i, v ≠ 0 ∧
          v.val ∈ (pulledGraph (h i) (z i)).map (γ g i).toLinearMap).card).card) := by
  intro moved choices
  refine common_complement_count s t choices _
    (fun g i => (W i).map (γ g i).toLinearMap ≠ W i)
    (fun g z => r ≤ ((moved g).filter fun i => ∃ v : W i, v ≠ 0 ∧
      v.val ∈ (pulledGraph (h i) (z i)).map (γ g i).toLinearMap).card)
    ht Finset.univ_nonempty move ?_
  intro g _ hg
  change t.card ≤ 4 * (moved g).card at hg
  have hsize : r*k ≤ (moved g).card := by omega
  unfold choices
  rw [Finset.card_univ]
  exact complement_threshold W B h (γ g) (moved g)
    (fun i hi => (mem_filter.mp hi).2) hsize
    (fun i hi => low i (mem_filter.mp hi).1) h0 h1 hx budget
end Q484.Stopping
