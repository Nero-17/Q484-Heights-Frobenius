import Q484.Smooth.Principal

theorem Q484.Smooth.n4DyadicEdgeBudget :
open NumberField Q484.Smooth in
∀ {F X Y : Type} [Field F] [NumberField F] (out : Matrix Y X F) (input : Matrix X Y F)
  (M bits : ℕ) (K₀ : ℝ), M + 2 ≤ bits →
  normalizedLogNorm (Ideal.span {(↑((2 : ℕ)^bits) : NumberField.RingOfIntegers F)}) / Real.log 2 ≤ K₀ →
  (∀ τ : F →+* ℂ, ∀ i j, ‖τ (out i j)‖ ≤ 2^M + 2/(2:ℝ)^bits) →
  (∀ τ : F →+* ℂ, ∀ i j, ‖τ (input i j)‖ ≤ 2^M + 2/(2:ℝ)^bits) →
  let D := 2^M + 2/(2:ℝ)^bits
  (∀ τ : F →ₐ[ℚ] ℂ, ∀ i j, ‖τ (out i j)‖ ≤ D) ∧
  (∀ τ : F →ₐ[ℚ] ℂ, ∀ i j, ‖τ (input i j)‖ ≤ D) ∧
  0 ≤ D ∧ D ≤ (2:ℝ)^K₀ := by
  intro F X Y _ _ out input M bits K₀ hbits hden ho hi D
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  rw [Q484.Smooth.normalizedLogNorm_natCast, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow, mul_div_cancel_right₀ _ hlog] at hden
  refine ⟨fun τ => ho τ.toRingHom, fun τ => hi τ.toRingHom, ?_, ?_⟩
  · unfold D
    positivity
  · have hsmall : 2 / (2:ℝ)^bits ≤ 2 :=
      div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    calc
      D ≤ (2:ℝ)^(M+2) := by
        unfold D
        rw [pow_add]
        norm_num
        linarith [one_le_pow₀ (n:=M) (by norm_num : (1:ℝ) ≤ 2)]
      _ ≤ (2:ℝ)^bits := pow_le_pow_right₀ (by norm_num) hbits
      _ ≤ (2:ℝ)^K₀ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hden
