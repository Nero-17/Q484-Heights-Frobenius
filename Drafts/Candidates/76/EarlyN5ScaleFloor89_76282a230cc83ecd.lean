import Mathlib
namespace Q484.Smooth
theorem earlyN5ScaleFloor89 (k m C T L : ℕ) (R : ℝ)
    (hk : 2 ≤ k) (hm : 1 ≤ m) (hr : 4 ≤ R)
    (hd : ((2 + (3*k+4)*(k*(3*2^k)) : ℕ) : ℝ) ≤ R)
    (ht : C + 3 < T) (hl : T ≤ L) :
    0 < k ∧ 4 ≤ ⌊R⌋₊ ∧ 2 + (3*k+4)*(k*(3*2^k)) ≤ ⌊R⌋₊ ∧
    1 ≤ ⌈(m:ℝ)*R^C⌉₊ ∧
    ⌈(m:ℝ)*R^C⌉₊ * ⌊R⌋₊^2 ≤ ⌊(m:ℝ)*R^T⌋₊ ∧
    ⌈(m:ℝ)*R^C⌉₊ * ⌊R⌋₊^3 ≤ ⌈(m:ℝ)*R^L⌉₊ := by
  have hr1 : 1 ≤ R := by linarith
  have hr0 : 0 ≤ R := by linarith
  have hh : 1 ≤ (m:ℝ)*R^C :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) (one_le_pow₀ hr1)
  have hin : (1:ℝ) ≤ (⌈(m:ℝ)*R^C⌉₊:ℝ) := hh.trans (Nat.le_ceil _)
  have hceil : (⌈(m:ℝ)*R^C⌉₊:ℝ) ≤ (m:ℝ)*R^C * R := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ (m:ℝ)*R^C by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hr)]
  have aux (j t : ℕ) (hjt : C+1+j ≤ t) :
      ((⌈(m:ℝ)*R^C⌉₊ * ⌊R⌋₊^j : ℕ) : ℝ) ≤ (m:ℝ)*R^t := by
    rw [Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ ((m:ℝ)*R^C * R) * R^j := mul_le_mul hceil
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hr0) j)
        (by positivity) (by positivity)
      _ = (m:ℝ)*R^(C+1+j) := by rw [pow_add R (C+1) j, pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 hjt) (by positivity)
  refine ⟨by omega, Nat.le_floor (by norm_num; exact hr), Nat.le_floor hd,
    by exact_mod_cast hin, Nat.le_floor (aux 2 T (by omega)), ?_⟩
  have h := (aux 3 L (by omega)).trans (Nat.le_ceil _)
  exact_mod_cast h
end Q484.Smooth
