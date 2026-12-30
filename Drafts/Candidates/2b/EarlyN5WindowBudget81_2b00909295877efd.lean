import Q484.Smooth.WaveTransfer
namespace Q484.Smooth
set_option maxHeartbeats 4000000
theorem earlyN5WindowBudget81 {I : Type} [Fintype I] (x B δ : ℝ) (U M P T bits k a : ℕ)
    (hq : (waveIndices x).card ≤ 2^U) (hd : Fintype.card I ≤ 2^(U/2))
    (hb : 1 ≤ B) (ha : B ≤ 2^a) (hδ : 0 ≤ δ)
    (herr : δ ≤ 1 / (2 : ℝ)^(P+U+2))
    (ht : U + (U/2+a+1)*(k*(3*2^k)) + 1 ≤ T)
    (hbits : P+U+(2*U+2*M+T+1)+4 ≤ bits) :
    let W := ((Fintype.card I : ℝ) * B + 1)^(k*(3*2^k))
    ((waveIndices x).card : ℝ) * (δ + (2 / (2 : ℝ)^bits) * W) ≤ 1 / 2^(P+1) ∧
    ((waveIndices x).card : ℝ) * (δ + W) ≤ 2^T := by
  intro W
  let L := (U/2+a+1)*(k*(3*2^k))
  have ht' : U + L + 1 ≤ T := ht
  have hb0 : 0 ≤ B := zero_le_one.trans hb
  have hw0 : 0 ≤ W := by unfold W; positivity
  have hc : (Fintype.card I : ℝ) ≤ 2^(U/2) := by exact_mod_cast hd
  have hq' : ((waveIndices x).card : ℝ) ≤ 2^U := by exact_mod_cast hq
  have hw : W ≤ 2^L := by
    unfold W L
    rw [pow_mul (2 : ℝ) (U/2+a+1) (k*(3*2^k))]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h := mul_le_mul hc ha hb0 (by positivity)
    rw [← pow_add] at h
    have hone : (1 : ℝ) ≤ 2^(U/2+a) := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    linarith
  have hr : (2 / (2 : ℝ)^bits) * W ≤ 1 / (2 : ℝ)^(P+U+2) := by
    refine (mul_le_mul_of_nonneg_left hw (by positivity : (0 : ℝ) ≤ 2 / 2^bits)).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      _ = (2 : ℝ)^(P+U+L+3) := by simp only [pow_add]; ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  constructor
  · refine (mul_le_mul hq' (add_le_add herr hr) (by positivity) (by positivity)).trans ?_
    apply le_of_eq
    simp only [pow_add]
    field_simp
    <;> ring
  · have he : δ ≤ 1 := by
      refine herr.trans ?_
      rw [div_le_iff₀ (by positivity), one_mul]
      exact one_le_pow₀ (by norm_num)
    have hw1 : (1 : ℝ) ≤ 2^L := one_le_pow₀ (by norm_num)
    refine (mul_le_mul hq' (add_le_add (he.trans hw1) hw) (by positivity) (by positivity)).trans ?_
    calc
      _ = (2 : ℝ)^(U+L+1) := by simp only [pow_add]; ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) ht'
end Q484.Smooth
