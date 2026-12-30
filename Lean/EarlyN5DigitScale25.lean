import Mathlib

namespace Q484.Unnumbered20

theorem earlyN5DigitScale25 (m k N r : ℕ) (R x : ℝ)
    (hN : N = m^k) (hR : 1 ≤ R) (hx : 0 ≤ x) (hscale : x^3 ≤ R)
    (hr : r < Nat.log 2 ⌊(N : ℝ) / R^20⌋₊) :
    (2 : ℤ)^r * (⌊x^3/2⌋₊ : ℤ) < (m : ℤ)^k := by
  have hp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hn : ⌊(N : ℝ) / R^20⌋₊ ≠ 0 := by
    intro he
    rw [he, Nat.log_zero_right] at hr
    exact Nat.not_lt_zero r hr
  have hpow : (2 : ℕ)^r ≤ ⌊(N : ℝ) / R^20⌋₊ :=
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hr.le).trans
      (Nat.pow_log_le_self 2 hn)
  have hkeep : (2 : ℝ)^r * R^20 ≤ N := by
    apply (le_div_iff₀ (by positivity : 0 < R^20)).mp
    exact le_trans (by exact_mod_cast hpow :
      (2 : ℝ)^r ≤ (⌊(N : ℝ) / R^20⌋₊ : ℝ)) (Nat.floor_le (by positivity))
  have hsmall : (⌊x^3/2⌋₊ : ℝ) < R^20 := by
    have hmono : R ≤ R^20 := by
      simpa only [pow_one] using pow_le_pow_right₀ hR (by decide : 1 ≤ (20 : ℕ))
    exact lt_of_le_of_lt (Nat.floor_le (by positivity : 0 ≤ x^3/2)) (by linarith)
  have h := lt_of_lt_of_le (mul_lt_mul_of_pos_left hsmall (by positivity : 0 < (2 : ℝ)^r)) hkeep
  rw [hN] at h
  exact_mod_cast h

end Q484.Unnumbered20
