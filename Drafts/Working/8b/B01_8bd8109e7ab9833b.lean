import Mathlib
namespace Q484.Scales

theorem bench15_B01 (u v x : ℝ) (hu : 1024 ≤ u) (hv : u ≤ v)
    (hx : v*u ≤ x) :
    Real.log 2 * (2*u+1) + -x/2 ≤ -u + Real.log 2 * (-v) := by
  have hl : Real.log 2 ≤ 1 := by
    simpa using Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
  have hv0 : 0 ≤ v := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 2*u+1+v by linarith),
    mul_nonneg hv0 (show 0 ≤ u-1024 by linarith)]
end Q484.Scales
