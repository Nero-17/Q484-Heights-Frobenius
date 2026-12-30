import Q484.Quant.Clear

namespace Q484.Quant

theorem ft16SupportPower {ι K : Type} [Fintype ι] [Field K]
    (f : MvPolynomial ι K) {r d j : ℕ} {H : ℝ}
    (hr : f.totalDegree ≤ r) (hH : 2 ≤ H) (hj : j ≤ d) :
    f.support.card ≤ (r + 1) ^ Fintype.card ι ∧
    ((f.support.card : ℝ) * (H ^ d) ^ (f.support.card + 1)) ^ j ≤
      H ^ normHeightExponent (Fintype.card ι) r d := by
  have hs := supportCardBound f hr
  have h1 : 1 ≤ H := by linarith
  have hc : (f.support.card : ℝ) ≤ H ^ f.support.card := by
    calc
      _ ≤ (2 : ℝ) ^ f.support.card := by
        exact_mod_cast (Nat.lt_two_pow_self (n := f.support.card)).le
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hH _
  refine ⟨hs, ?_⟩
  calc
    _ ≤ (H ^ f.support.card * (H ^ d) ^ (f.support.card + 1)) ^ j :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right hc (by positivity)) _
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ h1 (Nat.mul_le_mul
        (Nat.add_le_add hs (Nat.mul_le_mul_left d (Nat.succ_le_succ hs))) hj)

end Q484.Quant
