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
  intro k
  induction k with
  | zero =>
    intro _ x
    simpa using h0 x
  | succ k ih =>
    intro hk x
    have hlt : k < q := hk
    have hpos : 0 ≤ B := (integral_nonneg (fun y => abs_nonneg (g k y))).trans (hB k hlt)
    rw [hstep k hlt x, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ ∫ y, |g k y| * B ^ k ∂ν := by
        apply integral_mono (hint k hlt x) ((hg k hlt).mul_const _)
        intro y
        exact mul_le_mul_of_nonneg_left (ih hlt.le _) (abs_nonneg _)
      _ ≤ B ^ (k + 1) := by
        rw [integral_mul_const, pow_succ']
        exact mul_le_mul_of_nonneg_right (hB k hlt) (pow_nonneg hpos _)
end Q484.PackSeven
