import EarlyN5LetterBudget84
import EarlyN5WindowBudget81

namespace Q484.Smooth
set_option maxHeartbeats 6000000
theorem earlyN5PrincipalBudget87 {I : Type} [Fintype I] (x B δ h : ℝ) (U M P T bits k a : ℕ)
    (hq : (waveIndices x).card ≤ 2^U) (hd : Fintype.card I ≤ 2^(U/2))
    (hb : 1 ≤ B) (ha : B ≤ 2^a) (he : 0 ≤ δ)
    (heps : δ ≤ 1 / (2 : ℝ)^(P+T+1))
    (ht : U + (U/2 + max (a+1) ((U/2+⌈h⌉₊+1)*k) + 1)*(k*(3*2^k)) + 1 ≤ T)
    (hbits : P+U+(2*U+2*M+T+1)+4 ≤ bits) :
    let d := k*(3*2^k)
    let W := max (B+δ) (((Fintype.card I : ℝ)*(2:ℝ)^h+1)^k)
    let ε := (Fintype.card I : ℝ)^d * (d+1 : ℕ) * W^d * δ
    1 ≤ W ∧ ((Fintype.card I : ℝ)*(2:ℝ)^h+1)^k ≤ W ∧
    (Fintype.card I : ℝ)^d * (d+1 : ℕ) * (B+δ)^d * δ ≤ ε ∧
    ε ≤ 1 / (2 : ℝ)^(P+U+2) ∧
    ((waveIndices x).card : ℝ) * (ε + (2 / (2 : ℝ)^bits) *
      (((Fintype.card I : ℝ)*W+1)^d)) ≤ 1 / 2^(P+1) ∧
    ((waveIndices x).card : ℝ) * (ε + (((Fintype.card I : ℝ)*W+1)^d)) ≤ 2^T := by
  intro d W ε
  have hb0 : 0 ≤ B := zero_le_one.trans hb
  have hδ : δ ≤ 1 := heps.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
  have hc : (Fintype.card I : ℝ) ≤ 2^(U/2) := by exact_mod_cast hd
  have hh : (2 : ℝ)^h ≤ (2 : ℝ)^⌈h⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil h)
  have hprod := mul_le_mul hc hh (by positivity) (by positivity)
  rw [← pow_add] at hprod
  have hbase : (Fintype.card I : ℝ)*(2:ℝ)^h+1 ≤ (2:ℝ)^(U/2+⌈h⌉₊+1) := by
    rw [pow_succ]
    linarith [one_le_pow₀ (n := U/2+⌈h⌉₊) (by norm_num : (1:ℝ) ≤ 2)]
  have hw : W ≤ (2:ℝ)^max (a+1) ((U/2+⌈h⌉₊+1)*k) := by
    apply max_le
    · refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_max_left _ _))
      rw [pow_succ]
      linarith [one_le_pow₀ (n := a) (by norm_num : (1:ℝ) ≤ 2)]
    · refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_max_right _ _))
      rw [pow_mul (2:ℝ) (U/2+⌈h⌉₊+1) k]
      exact pow_le_pow_left₀ (by positivity) hbase k
  have hw1 : 1 ≤ W := (hb.trans (le_add_of_nonneg_right he)).trans (le_max_left _ _)
  refine ⟨hw1, le_max_right _ _, ?_, earlyN5LetterBudget84 @earlyN5WindowBudget81
    (I := I) x W δ U M P T bits k _ hq hd hw1 hw he heps ht hbits⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0 ≤ B + δ) (le_max_left _ _) d) (by positivity)) he
end Q484.Smooth
