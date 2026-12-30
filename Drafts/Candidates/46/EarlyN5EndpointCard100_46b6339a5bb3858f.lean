import Q484.Smooth.GridCard

namespace Q484.Smooth

theorem earlyN5EndpointCard100 {I : Type} [Fintype I] {H b N s U : ℕ}
    (L : Matrix I (testGrid H b N) ℂ) (R : Matrix (testGrid H b N) I ℂ)
    (hRL : R * L = 1) (hi : Fintype.card I ≤ 2^(U/2))
    (P radius a : ℝ) (hbudget : (U : ℝ) ≤ P * radius ^ a) :
    Fintype.card (sliceEndpoint H b N s) = 2^(b*s) * Fintype.card (sliceData H b N s) ∧
    Fintype.card (sliceEndpoint H b N s) ≤ Fintype.card I ∧
    Real.sqrt (↑(2^(b*s) * (Fintype.card (sliceEndpoint H b N s) *
      Fintype.card (sliceEndpoint H b N s)) : ℕ) : ℝ) ≤ (2:ℝ)^(P * radius ^ a) ∧
    (Fintype.card (sliceEndpoint H b N s) : ℝ) * Fintype.card I ≤ (2:ℝ)^(P * radius ^ a) := by
  have hw : Fintype.card (sliceWords b s) = 2^(b*s) := by
    simp [sliceWords, Fintype.card_fun]
  have he := (Fintype.card_le_of_embedding (gridEmbed N s b H)).trans (gridCard L R hRL)
  have ho := fullSliceHalf (U := U) (gridSliceBudget s L R hRL hi)
  rw [Fintype.card_prod, Fintype.card_prod, hw] at ho
  have hp : (2:ℝ)^U ≤ (2:ℝ)^(P * radius ^ a) := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) hbudget
  refine ⟨?_,he,le_trans ?_ hp,le_trans ?_ hp⟩
  · unfold sliceEndpoint
    rw [Fintype.card_prod, hw, Nat.mul_comm]
  · apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    rw [← pow_mul, Nat.mul_comm U 2]
    exact_mod_cast ho
  · have hd := Nat.mul_le_mul (he.trans hi) hi
    rw [← pow_add] at hd
    exact_mod_cast hd.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show U/2 + U/2 ≤ U by omega))

end Q484.Smooth
