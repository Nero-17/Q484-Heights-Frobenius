import Mathlib
namespace Q484.PackSeven

theorem bench18_B19 {A B r : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 < r)
    (q n : ℕ) (h : B * 2 ^ n ≤ r) :
    A * min 1 ((B / r) ^ q) ≤ A * ((1 / 2 : ℝ) ^ q) ^ n := by
  solve | rfl | assumption | simp_all | omega | ring | positivity | aesop
end Q484.PackSeven
