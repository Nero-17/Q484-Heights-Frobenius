import Mathlib
namespace Q484.Smooth

theorem earlyN5PhysicalFloor139 (R₀ : ℝ) (h : 12 ≤ R₀) (dim err : ℕ)
    (price : (err : ℝ) * R₀^3 ≤ dim) :
    2 ≤ ⌈R₀⌉₊ ∧ R₀ ≤ (⌈R₀⌉₊ : ℝ) ∧
    12 ≤ ⌊R₀⌋₊ ∧ 0 < ⌊R₀⌋₊ ∧ (⌊R₀⌋₊ : ℝ) ≤ R₀ ∧
    err ≤ dim / ⌊R₀⌋₊^3 ∧
    1728 * ((dim / ⌊R₀⌋₊^3 : ℕ) : ℝ) * R₀^3 ≤ 2197 * (dim : ℝ) := by
  have hr : 0 ≤ R₀ := by linarith
  have hf : 12 ≤ ⌊R₀⌋₊ := Nat.le_floor (by norm_num; exact h)
  have hp : 0 < ⌊R₀⌋₊ := by omega
  have hc : (2 : ℝ) ≤ (⌈R₀⌉₊ : ℝ) := (show (2 : ℝ) ≤ R₀ by linarith).trans (Nat.le_ceil _)
  refine ⟨by exact_mod_cast hc, Nat.le_ceil _, hf, hp, Nat.floor_le hr, ?_, ?_⟩
  · apply (Nat.le_div_iff_mul_le (pow_pos hp 3)).mpr
    exact_mod_cast (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hr) 3) (Nat.cast_nonneg err)).trans price
  · have hf' : (12 : ℝ) ≤ (⌊R₀⌋₊ : ℝ) := by exact_mod_cast hf
    have ratio : 12 * R₀ ≤ 13 * (⌊R₀⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one R₀]
    have cube := pow_le_pow_left₀ (by positivity) ratio 3
    have pay : ((dim / ⌊R₀⌋₊^3 : ℕ) : ℝ) * (⌊R₀⌋₊ : ℝ)^3 ≤ (dim : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self dim (⌊R₀⌋₊^3)
    calc
      _ = ((dim / ⌊R₀⌋₊^3 : ℕ) : ℝ) * (12 * R₀)^3 := by ring
      _ ≤ ((dim / ⌊R₀⌋₊^3 : ℕ) : ℝ) * (13 * (⌊R₀⌋₊ : ℝ))^3 :=
        mul_le_mul_of_nonneg_left cube (Nat.cast_nonneg _)
      _ = 2197 * (((dim / ⌊R₀⌋₊^3 : ℕ) : ℝ) * (⌊R₀⌋₊ : ℝ)^3) := by ring
      _ ≤ 2197 * (dim : ℝ) := mul_le_mul_of_nonneg_left pay (by norm_num)
end Q484.Smooth
