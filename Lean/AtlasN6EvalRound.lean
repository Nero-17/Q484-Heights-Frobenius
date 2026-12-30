import Mathlib

namespace Q484.AtlasN6EvalRound

theorem pointwise : ∀ (ι : Type) (S : Finset ι) (a q w : ι → ℂ) (b D : ℕ) (A : ℝ),
    1 ≤ A → (∀ i ∈ S, ‖a i - q i‖ ≤ 2 / (2 : ℝ)^b) →
    (∀ i ∈ S, ‖w i‖ ≤ A^D) →
    ‖(∑ i ∈ S, a i * w i) - ∑ i ∈ S, q i * w i‖ ≤
      (S.card : ℝ) * (2 / (2 : ℝ)^b) * A^D := by
  intro ι S a q w b D A _hA ha hw
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ S, (2 / (2 : ℝ)^b) * A^D := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← sub_mul, norm_mul]
      exact mul_le_mul (ha i hi) (hw i hi) (norm_nonneg _) (by positivity)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

theorem uniform : ∀ (ι X : Type) (S : Finset ι) (a q : ι → ℂ) (w : X → ι → ℂ)
    (b D : ℕ) (A : ℝ), 1 ≤ A → (∀ i ∈ S, ‖a i - q i‖ ≤ 2 / (2 : ℝ)^b) →
    (∀ x i, i ∈ S → ‖w x i‖ ≤ A^D) →
    ∀ x, ‖(∑ i ∈ S, a i * w x i) - ∑ i ∈ S, q i * w x i‖ ≤
      (S.card : ℝ) * (2 / (2 : ℝ)^b) * A^D := by
  intro ι X S a q w b D A hA ha hw x
  exact pointwise ι S a q (w x) b D A hA ha (hw x)

end Q484.AtlasN6EvalRound
