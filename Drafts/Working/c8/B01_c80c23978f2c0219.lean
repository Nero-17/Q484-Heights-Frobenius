import Mathlib
namespace Q484.Scales

theorem bench15_B01 (u v x : ℝ) (hu : 1024 ≤ u) (hv : u ≤ v)
    (hx : v*u ≤ x) :
    Real.log 2 * (2*u+1) + -x/2 ≤ -u + Real.log 2 * (-v) := by
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hsum : 0 ≤ 2*u+1+v := by linarith
  have hprod : 1024*v ≤ v*u := by linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ v by linarith)]
  linarith [mul_le_mul_of_nonneg_right hlog hsum]

end Q484.Scales
