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
    have hlt : k < q := hk
    have hn : 0 ≤ B := (integral_nonneg (fun y => abs_nonneg (g k y))).trans (hB k hlt)
    rw [hstep k hlt x]
    calc
      _ ≤ ∫ y, |g k y| * |f k (shift x y)| ∂ν := by
        simpa only [Real.norm_eq_abs, abs_mul] using (norm_integral_le_integral_norm (μ := ν) (fun y => g k y * f k (shift x y)))
      _ ≤ ∫ y, |g k y| * B ^ k ∂ν := by
        exact integral_mono (hint k hlt x) ((hg k hlt).mul_const _) (fun y => mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hlt) _) (abs_nonneg _))
      _ ≤ B ^ (k + 1) := by
        rw [integral_mul_const, pow_succ']
        exact mul_le_mul_of_nonneg_right (hB k hlt) (pow_nonneg hn _)
end Q484.PackSeven
