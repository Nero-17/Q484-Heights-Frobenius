import Mathlib
namespace Q484.PackSeven
open MeasureTheory

theorem bench18_B23 {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (f g : ℕ → X → ℝ) (shift : X → X → X)
    (B : ℝ) (q : ℕ) (h0 : ∀ x, |f 0 x| ≤ 1)
    (hstep : ∀ k < q, ∀ x,
      f (k + 1) x = ∫ y, g k y * f k (shift x y) ∂ν)
    (hg : ∀ k < q, Integrable (fun y => |g k y|) ν)
    (hint : ∀ k < q, ∀ x,
      Integrable (fun y => |g k y| * |f k (shift x y)|) ν)
    (hB : ∀ k < q, (∫ y, |g k y| ∂ν) ≤ B) :
    ∀ k ≤ q, ∀ x, |f k x| ≤ B ^ k := by
  intro k hk
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    intro x
    have h : k < q := hk
    have hprev := ih h.le
    rw [hstep k h x, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ ∫ y, |g k y| * B ^ k ∂ν := by
        apply integral_mono (hint k h x) ((hg k h).mul_const _)
        intro y
        exact mul_le_mul_of_nonneg_left (hprev _) (abs_nonneg _)
      _ ≤ B ^ (k+1) := by
        rw [integral_mul_const, pow_succ']
        exact mul_le_mul_of_nonneg_right (hB k h) ((abs_nonneg _).trans (hprev x))
end Q484.PackSeven
