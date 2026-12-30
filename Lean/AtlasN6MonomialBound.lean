import Mathlib

namespace Q484.AtlasN6MonomialBound

theorem uniform : ∀ (ι J X : Type) (S : Finset ι) (T : Finset J)
    (z : X → J → ℂ) (e : ι → J → ℕ) (D : ℕ) (A : ℝ),
    1 ≤ A → (∀ x j, j ∈ T → ‖z x j‖ ≤ A) →
    (∀ i ∈ S, ∑ j ∈ T, e i j ≤ D) →
    ∀ x i, i ∈ S → ‖∏ j ∈ T, z x j ^ e i j‖ ≤ A ^ D := by
  intro ι J X S T z e D A hA hz he x i hi
  rw [norm_prod]
  calc
    _ ≤ ∏ j ∈ T, A ^ e i j := by
      refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) ?_
      intro j hj
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hz x j hj) _
    _ = A ^ (∑ j ∈ T, e i j) := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ A ^ D := pow_le_pow_right₀ hA (he i hi)

end Q484.AtlasN6MonomialBound
