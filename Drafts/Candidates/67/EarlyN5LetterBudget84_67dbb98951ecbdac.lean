import Q484.Smooth.WaveTransfer
namespace Q484.Smooth
set_option maxHeartbeats 5000000
theorem earlyN5LetterBudget84 (budget : ∀ {I : Type} [Fintype I] (x B δ : ℝ) (U M P T bits k a : ℕ)
    (hq : (waveIndices x).card ≤ 2^U) (hd : Fintype.card I ≤ 2^(U/2))
    (hb : 1 ≤ B) (ha : B ≤ 2^a) (hδ : 0 ≤ δ)
    (herr : δ ≤ 1 / (2 : ℝ)^(P+U+2))
    (ht : U + (U/2+a+1)*(k*(3*2^k)) + 1 ≤ T)
    (hbits : P+U+(2*U+2*M+T+1)+4 ≤ bits),
    let W := ((Fintype.card I : ℝ) * B + 1)^(k*(3*2^k))
    ((waveIndices x).card : ℝ) * (δ + (2 / (2 : ℝ)^bits) * W) ≤ 1 / 2^(P+1) ∧
    ((waveIndices x).card : ℝ) * (δ + W) ≤ 2^T)
    {I : Type} [Fintype I] (x B ε : ℝ) (U M P T bits k a : ℕ)
    (hq : (waveIndices x).card ≤ 2^U) (hd : Fintype.card I ≤ 2^(U/2))
    (hb : 1 ≤ B) (ha : B ≤ 2^a) (he : 0 ≤ ε)
    (heps : ε ≤ 1 / (2 : ℝ)^(P+T+1))
    (ht : U + (U/2+a+1)*(k*(3*2^k)) + 1 ≤ T)
    (hbits : P+U+(2*U+2*M+T+1)+4 ≤ bits) :
    let d := k*(3*2^k)
    let δ := (Fintype.card I : ℝ)^d * (d+1 : ℕ) * B^d * ε
    let W := ((Fintype.card I : ℝ) * B + 1)^d
    δ ≤ 1 / (2 : ℝ)^(P+U+2) ∧
    ((waveIndices x).card : ℝ) * (δ + (2 / (2 : ℝ)^bits) * W) ≤ 1 / 2^(P+1) ∧
    ((waveIndices x).card : ℝ) * (δ + W) ≤ 2^T := by
  intro d δ W
  have hB : 0 ≤ B := zero_le_one.trans hb
  have hc : (Fintype.card I : ℝ) ≤ 2^(U/2) := by exact_mod_cast hd
  have hn : (↑(d+1 : ℕ) : ℝ) ≤ 2^d := by
    exact_mod_cast (show d+1 ≤ 2^d from Nat.lt_two_pow_self)
  have hcoef : (Fintype.card I : ℝ)^d * (d+1 : ℕ) * B^d ≤
      (2 : ℝ)^((U/2+a+1)*d) := by
    calc
      _ ≤ ((2 : ℝ)^(U/2))^d * 2^d * ((2 : ℝ)^a)^d :=
        mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hc d) hn
          (by positivity) (by positivity)) (pow_le_pow_left₀ hB ha d)
          (by positivity) (by positivity)
      _ = _ := by rw [pow_mul (2 : ℝ) (U/2+a+1) d, pow_add, pow_add, pow_one, mul_pow, mul_pow]; ring
  have herr : δ ≤ 1 / (2 : ℝ)^(P+U+2) := by
    refine (mul_le_mul hcoef heps he (by positivity)).trans ?_
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      ← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    change U + (U/2+a+1)*d + 1 ≤ T at ht
    omega
  exact ⟨herr, budget (I := I) x B δ U M P T bits k a hq hd hb ha
    (by unfold δ; positivity) herr ht hbits⟩
end Q484.Smooth
