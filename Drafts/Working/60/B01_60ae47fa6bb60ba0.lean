import Mathlib
namespace Q484.Scales

theorem bench15_B01 (u v x : ℝ) (hu : 1024 ≤ u) (hv : u ≤ v)
    (hx : v*u ≤ x) :
    Real.log 2 * (2*u+1) + -x/2 ≤ -u + Real.log 2 * (-v) := by
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  have hv0 : 0 ≤ v := by linarith
  have hprod : 1024 * v ≤ x := by
    nlinarith [mul_nonneg hv0 (sub_nonneg.mpr hu)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hlog) (show 0 ≤ 2*u+1+v by linarith)]

end Q484.Scales
