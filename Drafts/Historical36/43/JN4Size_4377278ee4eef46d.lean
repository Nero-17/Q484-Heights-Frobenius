import Mathlib

namespace Q484.N4Trace

theorem jointSizeProduct {x y a b c : ℝ}
    (hx : |x| ≤ Real.exp a) (hy : |y| ≤ Real.exp b)
    (h : a + b ≤ c) : |x * y| ≤ Real.exp c := by
  rw [abs_mul]
  calc
    _ ≤ Real.exp a * Real.exp b :=
      mul_le_mul hx hy (abs_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (a + b) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr h

theorem jointSizeFixedFactor {k x a b : ℝ} (hk : 0 < k)
    (hx : |x| ≤ Real.exp a) (h : Real.log k + a ≤ b) :
    |k * x| ≤ Real.exp b := by
  apply jointSizeProduct (a := Real.log k) _ hx h
  rw [Real.exp_log hk, abs_of_pos hk]

end Q484.N4Trace
