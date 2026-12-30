import Mathlib
namespace Q484.PackSeven
open MeasureTheory

theorem bench18_B22 (q : ℕ) (f g : ℕ → ℂ) (A B : ℝ)
    (hf : ∀ k ≤ q, ‖f k‖ ≤ A * B ^ k) (hg : ∀ k ≤ q, ‖g k‖ ≤ B ^ k) :
    ‖∑ k ∈ Finset.range (q + 1), (q.choose k : ℂ) * f k * g (q-k)‖ ≤
      A * (B+B)^q := by

  rw [add_pow, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  have h k' (hk' : k' ≤ q) := hg k' hk'
  have hkq : k ≤ q := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  calc
    _ ≤ ((q.choose k : ℝ) * (A * B ^ k)) * B ^ (q-k) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hf k hkq) (by positivity))
        (h (q-k) (Nat.sub_le _ _)) (norm_nonneg _)
        (mul_nonneg (by positivity) ((norm_nonneg _).trans (hf k hkq)))
    _ = _ := by ring
end Q484.PackSeven
