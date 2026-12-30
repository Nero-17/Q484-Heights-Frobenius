import Q484.SignedFull.DirectTorusLogCost

namespace Q484.Local

theorem u8TwoGridJetHeightCap :
∀ (T c : ℕ) (hT : 1 ≤ T) (Hmax Δ M : ℝ) (hM : 0 ≤ M),
  let K := M + max 0 ((T : ℝ) * Hmax + Δ) + 2 +
    (c : ℝ) * T * Real.logb 2 (T : ℝ) +
    ((3*c+2 : ℕ) : ℝ) * Real.logb 2 (2 * (T : ℝ))
  0 ≤ K ∧
  (∀ size : ℝ, size ≤ (2 : ℝ) ^ M → size ≤ (2 : ℝ) ^ K) ∧
  ∀ (H : ℝ), 0 ≤ H → H ≤ Hmax →
    let B : ℕ := ⌈(T : ℝ) * H + Δ⌉₊ + 1
    ∀ (Hfinite fee₀ fee₁ archFee : ℝ),
      Hfinite + fee₀ + fee₁ + archFee ≤ M →
      Hfinite + fee₀ + fee₁ + archFee + B + c * Real.logb 2 (T.factorial : ℝ) +
        ((3*c+2 : ℕ) : ℝ) * Real.logb 2 (2 * (T : ℝ)) ≤ K ∧
      ∀ (b r₀ r₁ : ℝ), b + r₀ + r₁ ≤ M →
        b + r₀ + r₁ + B + c * Real.logb 2 (T.factorial : ℝ) ≤ K := by
  intro T c hT Hmax Δ M hM K
  have ht : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hl := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) ht
  have hl' := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    (show (1 : ℝ) ≤ 2 * (T : ℝ) by linarith)
  have hc : 0 ≤ (c : ℝ) * T * Real.logb 2 (T : ℝ) :=
    mul_nonneg (by positivity) hl
  have ha : 0 ≤ ((3*c+2 : ℕ) : ℝ) * Real.logb 2 (2 * (T : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) hl'
  have hm : M ≤ K := by
    dsimp only [K]
    linarith only [hc, ha, le_max_left (0 : ℝ) ((T : ℝ) * Hmax + Δ)]
  refine ⟨hM.trans hm, fun size hs => hs.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hm), ?_⟩
  intro H _ hH B Hfinite fee₀ fee₁ archFee hcost
  have hB : (B : ℝ) ≤ max 0 ((T : ℝ) * Hmax + Δ) + 2 := by
    have hle := Nat.ceil_mono ((add_le_add_left
      (mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg T)) Δ).trans
        (le_max_right (0 : ℝ) ((T : ℝ) * Hmax + Δ)))
    have hceil := Nat.ceil_lt_add_one (le_max_left (0 : ℝ) ((T : ℝ) * Hmax + Δ))
    dsimp only [B]
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [hceil, (Nat.cast_le (α := ℝ)).mpr hle]
  have hf := mul_le_mul_of_nonneg_left (Q484.HeightGrid.factorial_log_cost T)
    (Nat.cast_nonneg (α := ℝ) c)
  rw [← mul_assoc] at hf
  dsimp only [K]
  constructor
  · linarith only [hB, hf, hcost]
  · intro b r₀ r₁ hrecv
    linarith only [hB, hf, hrecv, ha]

end Q484.Local
