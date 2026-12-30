import Mathlib

namespace Q484.Smooth

theorem jetCeilRatio508 (k d m : ℕ) (X R : ℝ)
    (hm : 0 < m) (hr : 1 ≤ R)
    (hcount : (⌈X ^ 3⌉₊ : ℝ) ^ k ≤ R ^ 20)
    (hcost : 3 * (k : ℝ) * ⌈X ^ 3⌉₊ * d ≤ R ^ 2) :
    let L := ⌈X ^ 3⌉₊
    let J := ⌈(m : ℝ) * R ^ 40⌉₊
    let T := ⌈(m : ℝ) * R ^ 20⌉₊ + L ^ k * m
    ((k * L * d * T : ℕ) : ℝ) / J ≤ (R ^ 18)⁻¹ := by
  intro L J T
  have hp : 0 < R := zero_lt_one.trans_le hr
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hb : (1 : ℝ) ≤ m * R ^ 20 := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ hr)
  have hj : (m : ℝ) * R ^ 40 ≤ J := Nat.le_ceil _
  have hjp : 0 < (J : ℝ) := lt_of_lt_of_le (by positivity) hj
  have ht : (T : ℝ) ≤ 3 * m * R ^ 20 := by
    dsimp only [T, L]
    push_cast
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ m * R ^ 20 by positivity)
    have hmul := mul_le_mul_of_nonneg_right hcount (Nat.cast_nonneg (α := ℝ) m)
    linarith only [hc, hmul, hb]
  rw [← one_div, div_le_div_iff₀ hjp (by positivity), one_mul]
  push_cast
  calc
    _ ≤ (k : ℝ) * L * d * (3 * m * R ^ 20) * R ^ 18 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity)
    _ = (3 * (k : ℝ) * L * d) * (m * R ^ 38) := by ring
    _ ≤ R ^ 2 * (m * R ^ 38) := mul_le_mul_of_nonneg_right hcost (by positivity)
    _ = (m : ℝ) * R ^ 40 := by ring
    _ ≤ _ := hj

#print axioms jetCeilRatio508
end Q484.Smooth
