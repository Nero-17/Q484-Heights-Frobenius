import Mathlib

namespace Q484.Unnumbered20

theorem earlyN5Invariant25 {E Register Shift Correction : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (S : Submodule ℂ E)
    (original changed : Bool ⊕ ((Register × Shift) ⊕ Correction) → E →L[ℂ] E)
    (h₀ : ∀ i, ∀ x ∈ S, original i x ∈ S)
    (h₁ : ∀ i, ∀ x ∈ S, changed i x ∈ S)
    (M error localization : ℝ) (hM : 1 ≤ M) (he : 0 ≤ error) (hl : 0 ≤ localization)
    (hb : ∀ i, ∀ x ∈ S, ‖original i x‖ ≤ M * ‖x‖)
    (hc : ∀ b, ∀ x ∈ S, ‖changed (.inl b) x - original (.inl b) x‖ ≤ error * ‖x‖)
    (hs : ∀ s, ∀ x ∈ S, ‖changed (.inr (.inl s)) x - original (.inr (.inl s)) x‖ ≤ localization * ‖x‖)
    (ht : ∀ t, ∀ x ∈ S, changed (.inr (.inr t)) x = original (.inr (.inr t)) x) :
    let before := fun i => (original i).restrict (h₀ i)
    let after := fun i => (changed i).restrict (h₁ i)
    (∀ i, ‖before i‖ ≤ M) ∧
    (∀ i, ‖after i - before i‖ ≤ error + localization) ∧
    (error + localization ≤ 1 → ∀ i, ‖after i‖ ≤ M + 1) := by
  intro before after
  have bound : ∀ i, ‖before i‖ ≤ M := by
    intro i
    exact (before i).opNorm_le_bound (zero_le_one.trans hM) fun x => hb i x.val x.property
  have diff : ∀ i, ‖after i - before i‖ ≤ error + localization := by
    intro i
    apply (after i - before i).opNorm_le_bound (add_nonneg he hl)
    intro x
    change ‖changed i x.val - original i x.val‖ ≤ (error + localization) * ‖x.val‖
    rcases i with b | (s | t)
    · exact (hc b x.val x.property).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hl) (norm_nonneg _))
    · exact (hs s x.val x.property).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left he) (norm_nonneg _))
    · rw [ht t x.val x.property, sub_self, norm_zero]
      exact mul_nonneg (add_nonneg he hl) (norm_nonneg _)
  refine ⟨bound, diff, ?_⟩
  intro h i
  calc
    ‖after i‖ = ‖before i + (after i - before i)‖ := by congr 1; abel
    _ ≤ ‖before i‖ + ‖after i - before i‖ := norm_add_le (before i) (after i - before i)
    _ ≤ M + 1 := add_le_add (bound i) ((diff i).trans h)

end Q484.Unnumbered20
