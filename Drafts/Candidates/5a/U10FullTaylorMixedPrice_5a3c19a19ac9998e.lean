import Q484.SignedFull.ActualTailScale
import Q484.Scales.Absorption

theorem Q484.ReceivingFull.u10FullTaylorMixedPrice :
∀ {Place : Type} (S : Finset Place) (M N : Place → ℝ)
  (δ B Nmax scale : ℝ) (bits d J : ℕ) (H : ℝ),
  0 ≤ B → B < δ → 1 ≤ Nmax →
  (∀ v ∈ S, 0 ≤ M v ∧ δ * (M v * 3 + 1) ≤ 1 ∧ 1 ≤ N v ∧ N v ≤ Nmax) →
  (∀ k : ℕ, k ≤ J →
    (2 : ℝ)^bits * (max 1 H)^d / (1 / (Nmax * 3))^k ≤ (2 : ℝ)^scale) →
  ∀ v ∈ S, ∀ s : ℝ, 0 ≤ s → s ≤ (2 : ℝ)^bits * (max 1 H)^d →
  ∀ k : ℕ, k ≤ J → ∀ n : ℕ, ∀ a : ℝ, 0 ≤ a →
    a * (1 / (M v * 3 + 1))^n ≤ s * (N v * 3)^k →
    B < 1 / (M v * 3 + 1) ∧ a * δ^n ≤ (2 : ℝ)^scale := by
  intro Place S M N δ B Nmax scale bits d J H hB hδ _ hMN hprice v hv s hs hsb k hk n a ha hmix
  obtain ⟨hm, hr, hn, hu⟩ := hMN v hv
  have hd : δ ≤ 1 / (M v * 3 + 1) := (le_div_iff₀ (by positivity)).mpr hr
  have hn0 : 0 ≤ N v * 3 := mul_nonneg (zero_le_one.trans hn) (by norm_num)
  have hp := hprice k hk
  rw [one_div, inv_pow, div_inv_eq_mul] at hp
  refine ⟨hδ.trans_le hd, ?_⟩
  calc
    _ ≤ a * (1 / (M v * 3 + 1))^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hB.trans hδ.le) hd n) ha
    _ ≤ s * (N v * 3)^k := hmix
    _ ≤ s * (Nmax * 3)^k := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hn0 (mul_le_mul_of_nonneg_right hu (by norm_num)) k) hs
    _ ≤ _ := (mul_le_mul_of_nonneg_right hsb
      (pow_nonneg (hn0.trans (mul_le_mul_of_nonneg_right hu (by norm_num))) k)).trans hp
