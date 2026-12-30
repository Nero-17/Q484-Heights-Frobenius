import Q484.Smooth.GlobalShiftRankBudget

namespace Q484.Smooth

theorem earlyN5RankFloor104 {G : Type} [Fintype G] {d J bad : ℕ} {x C : ℝ}
    (hx : 8 ≤ x) (hc : 2^22*C ≤ x)
    (hb : (bad:ℝ) ≤ C*(x^30)⁻¹*Fintype.card (JetIndex d J × G))
    (hsize : ⌈x⌉₊^8 ≤ Fintype.card G) :
    (Fintype.card G / ⌈x⌉₊^8) * ⌈x⌉₊^8 ≤ Fintype.card G ∧
    bad ≤ (Fintype.card G / ⌈x⌉₊^8) * (jetIndices d J).card := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hc' : C ≤ x / 2^22 := by linarith
  have hceil : (⌈x⌉₊ : ℝ) ≤ 2*x :=
    (Nat.ceil_lt_add_one hx0.le).le.trans (by linarith)
  have hsmall : C * (x^30)⁻¹ * (2 * (⌈x⌉₊ : ℝ)^8) ≤ 1 := by
    calc
      _ ≤ (x / 2^22) * (x^30)⁻¹ * (2 * (2*x)^8) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right hc' (by positivity)
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hceil 8) (by norm_num)
        · positivity
        · positivity
      _ ≤ 1 := by
        have hpow : x^9 ≤ x^30 := pow_le_pow_right₀ hx1 (by decide)
        field_simp
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx1) (by norm_num)
  have hj : (jetIndices d J).card = Fintype.card (JetIndex d J) := by
    have h := Fintype.card_congr (globalJetOrder Unit d J)
    simpa using h.symm
  have hb' : bad * (2 * ⌈x⌉₊^8) ≤ Fintype.card (JetIndex d J) * Fintype.card G := by
    rw [Fintype.card_prod] at hb
    have h := mul_le_mul_of_nonneg_right hb (show 0 ≤ 2 * (⌈x⌉₊ : ℝ)^8 by positivity)
    rw [mul_right_comm] at h
    have h' := h.trans (mul_le_of_le_one_left (by positivity) hsmall)
    exact_mod_cast h'
  have hp : 0 < ⌈x⌉₊^8 := pow_pos (Nat.ceil_pos.mpr hx0) _
  have hq : 1 ≤ Fintype.card G / ⌈x⌉₊^8 :=
    (Nat.le_div_iff_mul_le hp).2 (by simpa using hsize)
  have hrem := Nat.mod_lt (Fintype.card G) hp
  have hmul := Nat.mul_le_mul_left (⌈x⌉₊^8) hq
  have hdiv := Nat.mod_add_div (Fintype.card G) (⌈x⌉₊^8)
  have hg : Fintype.card G ≤ 2 * (⌈x⌉₊^8 * (Fintype.card G / ⌈x⌉₊^8)) := by
    rw [Nat.mul_one] at hmul
    omega
  refine ⟨Nat.div_mul_le_self _ _, ?_⟩
  rw [hj]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 * ⌈x⌉₊^8 by positivity)
  exact hb'.trans ((Nat.mul_le_mul_left _ hg).trans (le_of_eq (by ring)))

end Q484.Smooth
