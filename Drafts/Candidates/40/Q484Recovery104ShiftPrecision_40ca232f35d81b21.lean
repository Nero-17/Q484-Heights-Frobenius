import Q484.Smooth.Scales

namespace Q484.Compression
open Q484.Smooth
set_option maxHeartbeats 2000000

theorem recovery104ShiftPrecision {X : Type} [Fintype X]
    (U m s base scale C T : ℕ) (R ε : ℝ)
    (hu : 4 ≤ U) (hbase : 1 ≤ base) (hscale : (2*U)^400 ≤ scale)
    (hc : 1 ≤ C) (ht : C+3 ≤ T)
    (hd : Fintype.card X ≤ 2^U) (hl : m*s ≤ U)
    (hr : 0 ≤ R) (hR : R ≤ (2 : ℝ)^(base*scale^C))
    (he : ε ≤ 1 / (2 : ℝ)^(base*scale^T)) :
    (Fintype.card X : ℝ) * R * ((Fintype.card X : ℝ)^(m*s) *
      (m*s+1 : ℕ) * R^(m*s)) * ε ≤ 1 / (2 : ℝ)^(U^400+U+2) := by
  have hD : (Fintype.card X : ℝ) ≤ (2 : ℝ)^U := by exact_mod_cast hd
  have hlen : m*s+1 ≤ 2*U := by omega
  have hn : ((m*s+1 : ℕ) : ℝ) ≤ (2 : ℝ)^(2*U) := by
    exact_mod_cast (hlen.trans (2*U).lt_two_pow_self.le)
  have hb : (Fintype.card X : ℝ) * R ≤ (2 : ℝ)^(2*U + base*scale^C) := by
    rw [pow_add]
    exact mul_le_mul (hD.trans (pow_le_pow_right₀ (by norm_num) (by omega))) hR hr
      (by positivity)
  have hF : (Fintype.card X : ℝ) * R * ((Fintype.card X : ℝ)^(m*s) *
      (m*s+1 : ℕ) * R^(m*s)) ≤
      (2 : ℝ)^(2*U + ((2*U)*(2*U) + 2*U + (base*scale^C)*(2*U))) := by
    calc
      _ = ((m*s+1 : ℕ) : ℝ) * ((Fintype.card X : ℝ)*R)^(m*s+1) := by
        rw [pow_succ, mul_pow]
        ring
      _ ≤ (2 : ℝ)^(2*U) * ((2 : ℝ)^(2*U + base*scale^C))^(2*U) := by
        exact mul_le_mul hn ((pow_le_pow_left₀ (by positivity) hb _).trans
          (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hlen)) (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← pow_mul, ← pow_add, add_mul]
        apply pow_le_pow_right₀ (by norm_num)
        omega
  have hexp : U^400+U+2 ≤ (2*U)^400+1 := by
    have h₁ := Nat.le_self_pow (by decide : 400 ≠ 0) U
    have h₂ : 4 ≤ (2 : ℕ)^400 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 2 ≤ 400)
    have h₃ := Nat.mul_le_mul_right (U^400) h₂
    rw [mul_pow]
    omega
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [← mul_div_assoc, mul_one]
  refine (div_le_div_of_nonneg_right hF (by positivity)).trans ?_
  exact (precision_scale (U := 2*U) (by omega) hbase hscale hc ht).trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hexp))

end Q484.Compression
