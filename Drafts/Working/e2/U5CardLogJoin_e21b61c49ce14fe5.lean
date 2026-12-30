import ShiftU5Registers
import ShiftU5ScaleLog

open Filter Asymptotics
namespace Q484.Sampling
noncomputable section

def u5CardH0 (d k m : ℕ) : ℕ :=
  let X := Real.logb 2 m
  let R := (2 : ℝ) ^ (Real.logb 2 X ^ 2)
  let L := ⌈X ^ 3⌉₊
  let p := (1 + d * L) ^ k - (d * L) ^ k
  ((m ^ k) ^ d * (⌈(m : ℝ) * R ^ 40⌉₊ - 1 + d).choose d) ^ (k * L) *
    (m ^ k) ^ p * (⌈(m : ℝ) * R ^ 20⌉₊ - 1 + p).choose p

theorem u5CardExponent (d k L : ℕ) (hk : 2 ≤ k) (hL : 1 ≤ L) :
    d * (k * L) + ((1 + d * L) ^ k - (d * L) ^ k) ≤
      (d * k + k * (1 + d) ^ (k - 1)) * L ^ (k - 1) := by
  have h : (1 + d * L) ^ k - (d * L) ^ k ≤ k * (1 + d * L) ^ (k - 1) := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ k by omega)] using
      shiftU5Proper (d * L) (k - 1)
  have h₁ : L ≤ L ^ (k - 1) := by
    simpa using (pow_le_pow_right₀ hL (show 1 ≤ k - 1 by omega))
  have h₂ : 1 + d * L ≤ (1 + d) * L := by rw [add_mul, one_mul]; omega
  rw [add_mul, Nat.mul_assoc k]
  refine Nat.add_le_add ?_ (h.trans ?_)
  · rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ h₁
  · rw [← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ _)

theorem u5CardLogJoin (d k : ℕ) (hk : 2 ≤ k) :
    (fun m : ℕ => Real.logb 2 (u5CardH0 d k m)) =O[atTop]
      (fun m : ℕ => ((⌈Real.logb 2 m ^ 3⌉₊ : ℕ) : ℝ) ^ (k - 1) * Real.logb 2 m) := by
  obtain ⟨C, hC, hscale⟩ := (shiftU5ScaleLog d k).exists_pos
  let A := d * k + k * (1 + d) ^ (k - 1)
  refine Asymptotics.IsBigO.of_bound (((2 * A : ℕ) : ℝ) * C) ?_
  filter_upwards [hscale.bound, eventually_ge_atTop (2 : ℕ)] with m hm hm2
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  let X := Real.logb 2 m
  let R := (2 : ℝ) ^ (Real.logb 2 X ^ 2)
  let L := ⌈X ^ 3⌉₊
  let p := (1 + d * L) ^ k - (d * L) ^ k
  let J := ⌈(m : ℝ) * R ^ 40⌉₊
  let J' := ⌈(m : ℝ) * R ^ 20⌉₊
  have hX : 0 < X := Real.logb_pos h2 hm1
  have hL : 1 ≤ L := Nat.ceil_pos.mpr (pow_pos hX _)
  have hn : 0 < m ^ k := pow_pos (by omega) _
  have hN : m ^ k ≤ shiftU5Envelope d k m := le_max_left _ _
  have hj : J - 1 + d ≤ shiftU5Envelope d k m :=
    le_trans (le_max_left _ (J' - 1 + p)) (le_max_right _ _)
  have hj' : J' - 1 + p ≤ shiftU5Envelope d k m :=
    le_trans (le_max_right (J - 1 + d) _) (le_max_right _ _)
  have hpos : 0 < u5CardH0 d k m := by
    change 0 < ((m ^ k) ^ d * (J - 1 + d).choose d) ^ (k * L) *
      (m ^ k) ^ p * (J' - 1 + p).choose p
    exact Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.mul_pos (pow_pos hn _)
      (Nat.choose_pos (by omega))) _) (pow_pos hn _)) (Nat.choose_pos (by omega))
  have hnon := Real.logb_nonneg h2
    (show (1 : ℝ) ≤ u5CardH0 d k m by exact_mod_cast (show 1 ≤ u5CardH0 d k m from hpos))
  have he : 0 ≤ Real.logb 2 (shiftU5Envelope d k m) := Real.logb_nonneg h2
    (by exact_mod_cast (show 1 ≤ shiftU5Envelope d k m from le_trans hn hN))
  change ‖Real.logb 2 (shiftU5Envelope d k m)‖ ≤ C * ‖X‖ at hm
  rw [Real.norm_eq_abs, abs_of_nonneg he, Real.norm_eq_abs, abs_of_pos hX] at hm
  have hlog : Real.logb 2 (u5CardH0 d k m) ≤
      ((2 * (d * (k * L) + p) : ℕ) : ℝ) * Real.logb 2 (shiftU5Envelope d k m) := by
    rw [Real.logb, Real.logb, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (shiftU5Log (m ^ k) J J' d p k L (shiftU5Envelope d k m) hn hN hj hj')
      (Real.log_pos h2).le
  have hmul : ((2 * (d * (k * L) + p) : ℕ) : ℝ) ≤
      ((2 * A : ℕ) : ℝ) * (L : ℝ) ^ (k - 1) := by
    exact_mod_cast (show 2 * (d * (k * L) + p) ≤ 2 * A * L ^ (k - 1) by
      rw [Nat.mul_assoc 2 A]
      exact Nat.mul_le_mul_left 2 (u5CardExponent d k L hk hL))
  change ‖Real.logb 2 (u5CardH0 d k m)‖ ≤ _ * ‖(L : ℝ) ^ (k - 1) * X‖
  rw [Real.norm_eq_abs, abs_of_nonneg hnon, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ (L : ℝ) ^ (k - 1) * X by positivity)]
  exact hlog.trans ((mul_le_mul hmul hm he (by positivity)).trans_eq (by ring))

end
end Q484.Sampling
