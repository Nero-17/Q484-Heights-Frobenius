import Mathlib
namespace Q484.PackSeven

theorem bench18_B19 {A B r : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 < r)
    (q n : ℕ) (h : B * 2 ^ n ≤ r) :
    A * min 1 ((B / r) ^ q) ≤ A * ((1 / 2 : ℝ) ^ q) ^ n := by
  apply mul_le_mul_of_nonneg_left _ hA
  refine (min_le_right _ _).trans ?_
  rw [← pow_mul, mul_comm q n, pow_mul]
  apply pow_le_pow_left₀ (div_nonneg hB hr.le) _ q
  rw [div_pow, one_pow, div_le_div_iff₀ hr (by positivity), one_mul]
  exact h
end Q484.PackSeven
