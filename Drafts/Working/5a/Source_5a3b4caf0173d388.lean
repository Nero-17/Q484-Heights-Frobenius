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
  | zero => simpa using (fun (_ : 0 ≤ q) x => h0 x)
  | succ k ih =>
    intro hk x
    have hlt : k < q := hk
    have hp : 0 ≤ B ^ k := (abs_nonneg _).trans (ih hlt.le x)
    rw [hstep k hlt x, pow_succ']
    calc
      _ ≤ ∫ y, |g k y * f k (shift x y)| ∂ν := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := ν) (fun y => g k y * f k (shift x y)))
      _ ≤ ∫ y, |g k y| * B ^ k ∂ν := by
        simp only [abs_mul]
        exact integral_mono (hint k hlt x) ((hg k hlt).mul_const _) (fun y =>
          mul_le_mul_of_nonneg_left (ih hlt.le (shift x y)) (abs_nonneg _))
      _ ≤ _ := by
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right (hB k hlt) hp
end Q484.PackSeven
