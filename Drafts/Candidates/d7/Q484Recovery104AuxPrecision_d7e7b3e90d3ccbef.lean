import Q484.Smooth.Relative

namespace Q484.Compression
open Q484.Smooth
set_option maxHeartbeats 1500000

theorem recovery104AuxPrecision (N s m H U : ℕ) [Nonempty (sliceData H m N s)]
    (hc : 2^(m*s) * Fintype.card (sliceData H m N s) ≤ 2^U)
    (hU : 1 ≤ U) (endpoint propagation shift : ℝ)
    (hb : endpoint + (propagation + shift) ≤ 3 / (2 : ℝ)^(U^400+U+2)) :
    2^(m*s) * Fintype.card (sliceData H m N s) ≤ 2^(2*U) ∧
    m*s ≤ 2^(2*U) ∧
    (2 : ℝ)^(m*s) * Real.sqrt (Fintype.card (sliceData H m N s) : ℝ) *
      (endpoint + (propagation + (shift + 1 / (2 : ℝ)^((2*U)^400+1)))) ≤
        1 / (2 : ℝ)^(U^400) := by
  have hd : 1 ≤ Fintype.card (sliceData H m N s) := Fintype.card_pos
  have hlarge : 2^U ≤ (2 : ℕ)^(2*U) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨hc.trans hlarge, ?_, ?_⟩
  · have h : m*s < 2^(m*s) := (m*s).lt_two_pow_self
    exact h.le.trans ((Nat.le_mul_of_pos_right _ hd).trans (hc.trans hlarge))
  have hfactor : (2 : ℝ)^(m*s) * Real.sqrt (Fintype.card (sliceData H m N s) : ℝ) ≤
      (2 : ℝ)^U := by
    have hd' : (1 : ℝ) ≤ Fintype.card (sliceData H m N s) := by exact_mod_cast hd
    refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr hd')) (by positivity)) ?_
    exact_mod_cast hc
  have hexp : U^400+U+2 ≤ (2*U)^400+1 := by
    have h₁ := Nat.le_self_pow (by decide : 400 ≠ 0) U
    have h₂ : 4 ≤ (2 : ℕ)^400 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 2 ≤ 400)
    have h₃ := Nat.mul_le_mul_right (U^400) h₂
    rw [mul_pow]
    omega
  have htail : 1 / (2 : ℝ)^((2*U)^400+1) ≤ 1 / (2 : ℝ)^(U^400+U+2) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hexp)
  rw [← add_assoc propagation, ← add_assoc endpoint]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add hb htail) (by positivity)) ?_
  refine le_trans (mul_le_mul_of_nonneg_right hfactor (by positivity)) ?_
  rw [pow_add (2 : ℝ) (U^400+U) 2, pow_add (2 : ℝ) (U^400) U]
  field_simp <;> ring

end Q484.Compression
