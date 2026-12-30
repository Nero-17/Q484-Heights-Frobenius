import Mathlib
open Metric MeasureTheory

theorem Q484.PositiveSection.atlasN6CutoffWeight {X : Type} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) (x : X)
    (a Lip C : ℝ) (M : ℕ) (w : X → ℝ) (f : X → ℂ)
    (ha : 0 < a) (hM : 1 ≤ (M : ℝ)) (hLip : 0 ≤ Lip) (hC : 0 ≤ C)
    (hw : ∀ y ∈ closedBall x (a / (M : ℝ)), 0 < w y)
    (hl : ∀ y ∈ closedBall x (a / (M : ℝ)),
      |Real.log (w x) - Real.log (w y)| ≤ Lip * dist y x)
    (hf : IntegrableOn (fun y => ‖f y‖ ^ 2) (closedBall x (a / (M : ℝ))) μ)
    (hwf : IntegrableOn (fun y => (‖f y‖ * w y ^ M) ^ 2) (closedBall x (a / (M : ℝ))) μ)
    (hmean : ‖f x‖ ^ 2 ≤ C * ∫ y in closedBall x (a / (M : ℝ)), ‖f y‖ ^ 2 ∂μ) :
    (∀ y ∈ closedBall x (a / (M : ℝ)), w x ^ M ≤ Real.exp (a * Lip) * w y ^ M) ∧
    (‖f x‖ * w x ^ M) ^ 2 ≤ C * Real.exp (a * Lip) ^ 2 *
      ∫ y in closedBall x (a / (M : ℝ)), (‖f y‖ * w y ^ M) ^ 2 ∂μ := by
  have hm : 0 < (M : ℝ) := zero_lt_one.trans_le hM
  have hx := hw x (mem_closedBall_self (div_pos ha hm).le)
  have ratio : ∀ y ∈ closedBall x (a / (M : ℝ)),
      w x ^ M ≤ Real.exp (a * Lip) * w y ^ M := by
    intro y hy
    have hypos := hw y hy
    have hd : dist y x * (M : ℝ) ≤ a :=
      (le_div_iff₀ hm).mp (mem_closedBall.mp hy)
    have hb := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (hl y hy)) hm.le
    apply (Real.log_le_log_iff (pow_pos hx M)
      (mul_pos (Real.exp_pos _) (pow_pos hypos M))).mp
    rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hypos M).ne',
      Real.log_exp, Real.log_pow, Real.log_pow]
    linarith only [hb, mul_le_mul_of_nonneg_right hd hLip]
  refine ⟨ratio, ?_⟩
  have hi : (w x ^ M) ^ 2 * (∫ y in closedBall x (a / (M : ℝ)), ‖f y‖ ^ 2 ∂μ) ≤
      Real.exp (a * Lip) ^ 2 *
        ∫ y in closedBall x (a / (M : ℝ)), (‖f y‖ * w y ^ M) ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul]
    apply setIntegral_mono_on (hf.integrable.const_mul _) (hwf.integrable.const_mul _)
      isClosed_closedBall.measurableSet
    intro y hy
    have h := pow_le_pow_left₀ (pow_pos hx M).le (ratio y hy) 2
    calc
      _ ≤ (Real.exp (a * Lip) * w y ^ M) ^ 2 * ‖f y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = _ := by ring
  calc
    _ = (w x ^ M) ^ 2 * ‖f x‖ ^ 2 := by ring
    _ ≤ (w x ^ M) ^ 2 * (C * ∫ y in closedBall x (a / (M : ℝ)), ‖f y‖ ^ 2 ∂μ) :=
      mul_le_mul_of_nonneg_left hmean (sq_nonneg _)
    _ = C * ((w x ^ M) ^ 2 * (∫ y in closedBall x (a / (M : ℝ)), ‖f y‖ ^ 2 ∂μ)) := by ring
    _ ≤ _ := by rw [mul_assoc C]; exact mul_le_mul_of_nonneg_left hi hC
