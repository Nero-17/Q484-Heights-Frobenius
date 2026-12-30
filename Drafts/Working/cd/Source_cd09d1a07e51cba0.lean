import Mathlib
namespace Q484.Scales

theorem bench15_B01 (u v x : ℝ) (hu : 1024 ≤ u) (hv : u ≤ v)
    (hx : v*u ≤ x) :
    Real.log 2 * (2*u+1) + -x/2 ≤ -u + Real.log 2 * (-v) := by

  have h : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hv' : 0 ≤ v := by linarith
  nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ 2*u+1+v by linarith), mul_nonneg (show 0 ≤ u-1024 by linarith) hv']
end Q484.Scales
