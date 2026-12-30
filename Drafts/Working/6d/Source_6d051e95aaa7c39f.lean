import Mathlib
namespace Q484.PackSeven

theorem bench18_B19 {A B r : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 < r)
    (q n : ℕ) (h : B * 2 ^ n ≤ r) :
    A * min 1 ((B / r) ^ q) ≤ A * ((1 / 2 : ℝ) ^ q) ^ n := by

  apply mul_le_mul_of_nonneg_left _ hA
  apply (min_le_right _ _).trans
  rw [← pow_mul, mul_comm q n, pow_mul]
  apply pow_le_pow_left₀ (div_nonneg hB hr.le)
  rw [one_div, inv_pow, div_le_iff₀ hr, inv_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)]
  exact h
end Q484.PackSeven
