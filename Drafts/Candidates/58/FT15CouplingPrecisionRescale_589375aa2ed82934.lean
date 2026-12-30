import Mathlib

namespace Q484.Quant
open Filter Asymptotics

theorem ft15CouplingPrecisionRescale : ∀ (P g loss : ℕ → ℝ),
    Filter.Tendsto P Filter.atTop Filter.atTop →
    Asymptotics.IsBigO Filter.atTop (fun n => Real.log (P n)) g →
    (∀ᶠ n in Filter.atTop, loss n ≤ 29 * P n) →
    Filter.Tendsto (fun n => 3 * P n) Filter.atTop Filter.atTop ∧
    Asymptotics.IsBigO Filter.atTop (fun n => Real.log (3 * P n)) g ∧
    ∀ᶠ n in Filter.atTop,
      (2 : ℝ) ^ (-30 * (3 * P n) + loss n) ≤ (2 : ℝ) ^ (-40 * P n) := by
  intro P g loss hP hg hl
  have hp := hP.eventually (eventually_ge_atTop (3 : ℝ))
  refine ⟨tendsto_atTop_mono' atTop ?_ hP, ?_, ?_⟩
  · filter_upwards [hp] with n hn
    change P n ≤ 3 * P n
    linarith
  · refine Asymptotics.IsBigO.trans (Asymptotics.IsBigO.of_bound 2 ?_) hg
    filter_upwards [hp] with n hn
    change ‖Real.log (3 * P n)‖ ≤ 2 * ‖Real.log (P n)‖
    have hpos : 0 < P n := by linarith
    have hm := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hn
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (show 1 ≤ P n by linarith)),
      abs_of_nonneg (Real.log_nonneg (show 1 ≤ 3 * P n by linarith))]
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hpos.ne']
    linarith
  · filter_upwards [hp, hl] with n hn h
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith

end Q484.Quant
