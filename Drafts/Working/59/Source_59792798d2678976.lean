import Mathlib
namespace Q484.Scales

theorem bench15_B01 (u v x : ℝ) (hu : 1024 ≤ u) (hv : u ≤ v)
    (hx : v*u ≤ x) :
    Real.log 2 * (2*u+1) + -x/2 ≤ -u + Real.log 2 * (-v) := by
  have hl : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h : 0 ≤ (1 - Real.log 2) * (2*u+1+v) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg (show 0 ≤ v by linarith) (show 0 ≤ u - 1024 by linarith)]
end Q484.Scales
