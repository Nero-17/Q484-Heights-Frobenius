import Q484.HeightFull.LongTorsionPoint

namespace Q484.Crystal
open Q484.Height

private theorem n22LargeY {K : Type} [NormedField K] [IsUltrametricDist K]
    (W : WeierstrassCurve.Affine K)
    (h₁ : ‖W.a₁‖ ≤ 1) (h₂ : ‖W.a₂‖ ≤ 1) (h₃ : ‖W.a₃‖ ≤ 1)
    (h₄ : ‖W.a₄‖ ≤ 1) (h₆ : ‖W.a₆‖ ≤ 1)
    (x y : K) (he : W.Equation x y) (hy : 1 < ‖y‖) : 1 < ‖x‖ := by
  by_contra! hx
  have eq : y^2 + (W.a₁*x + W.a₃)*y = x^3 + (W.a₂*x^2 + W.a₄*x + W.a₆) := by
    linear_combination (W.equation_iff ..).mp he
  have mul1 : ∀ a b : K, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖a*b‖ ≤ 1 := by
    intro a b ha hb
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hb
  have add1 : ∀ a b : K, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖a+b‖ ≤ 1 :=
    fun a b ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  have xp : ∀ n : ℕ, ‖x^n‖ ≤ 1 := by
    intro n
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hx
  have hb := add1 _ _ (xp 3) (add1 _ _
    (add1 _ _ (mul1 _ _ h₂ (xp 2)) (mul1 _ _ h₄ hx)) h₆)
  rw [← eq] at hb
  have hl := add1 _ _ (mul1 _ _ h₁ hx) h₃
  have ht := IsUltrametricDist.norm_add_le_max (y^2 + (W.a₁*x + W.a₃)*y) (-((W.a₁*x + W.a₃)*y))
  rw [add_neg_cancel_right, norm_neg, norm_pow, norm_mul] at ht
  exact (lt_mul_of_one_lt_right (zero_lt_one.trans hy) hy).not_ge
    (by rw [← sq]; exact ht.trans (max_le (hb.trans hy.le)
      (mul_le_of_le_one_left (norm_nonneg _) hl)))

theorem n22StepActual {K : Type} [NormedField K] [IsUltrametricDist K]
    [CharZero K] [DecidableEq K] (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (h₁ : ‖W.a₁‖ ≤ 1) (h₂ : ‖W.a₂‖ ≤ 1) (h₃ : ‖W.a₃‖ ≤ 1)
    (h₄ : ‖W.a₄‖ ≤ 1) (h₆ : ‖W.a₆‖ ≤ 1)
    (P : W.Point) (hp : P ≠ 0) (z : W.Point → K)
    (parameter : ∀ Q, z Q = -(affineCoords W Q false / affineCoords W Q true)) :
    1 < ‖affineCoords W P false‖ → ‖z P‖ < 1 →
    ∀ Q : W.Point, (Q = 0 ∨ 1 < ‖affineCoords W Q false‖) → ‖z Q‖ ≤ ‖z P‖ →
      ((P+Q) = 0 ∨ 1 < ‖affineCoords W (P+Q) false‖) ∧
        ‖z (P+Q) - z P - z Q‖ ≤ ‖z P‖^2 := by
  intro hx hr Q good hu
  have eqn : ∀ R : W.Point, R ≠ 0 →
      W.Equation (affineCoords W R false) (affineCoords W R true) := by
    intro R hn
    cases R with
    | zero => exact (hn rfl).elim
    | some _ _ h => exact h.1
  by_cases hq : Q = 0
  · subst Q
    have hz : z 0 = 0 := by rw [parameter]; simp [affineCoords]
    rw [add_zero, hz, sub_self, sub_zero, norm_zero]
    exact ⟨Or.inr hx, sq_nonneg _⟩
  obtain ⟨hy,_,_,hw,_⟩ := long_ball_norm W h₁ h₂ h₃ h₄ h₆ _ _ (eqn P hp) hx
  obtain ⟨hv,_,_,hv',_⟩ := long_ball_norm W h₁ h₂ h₃ h₄ h₆ _ _ (eqn Q hq) (good.resolve_left hq)
  have zn : ∀ R, ‖affineCoords W R false / affineCoords W R true‖ = ‖z R‖ := by
    intro R
    rw [parameter, norm_neg]
  rw [zn] at hw hv'
  obtain ⟨mem,err⟩ := longBallPointStep W h₁ h₂ h₃ h₄ h₆ (norm_nonneg _) hr
    P Q hp hq hy hv (zn P).le hw.le ((zn Q).le.trans hu)
    (hv'.le.trans (pow_le_pow_left₀ (norm_nonneg _) hu 3))
  constructor
  · by_cases h : P+Q = 0
    · exact Or.inl h
    obtain ⟨hne,hb⟩ := mem.resolve_left h
    have him := hb.trans_lt (pow_lt_one₀ (norm_nonneg _) hr (by decide))
    rw [norm_div, norm_one] at him
    exact Or.inr (n22LargeY W h₁ h₂ h₃ h₄ h₆ _ _ (eqn _ h)
      (by simpa using (div_lt_iff₀ (norm_pos_iff.mpr hne)).mp him))
  · rw [parameter (P+Q), parameter Q, parameter P, norm_neg]
    rw [show ∀ a b c : K, -a - -b - -c = -(a-b-c) from fun a b c => by ring, norm_neg]
    rw [zn]
    exact err

end Q484.Crystal
