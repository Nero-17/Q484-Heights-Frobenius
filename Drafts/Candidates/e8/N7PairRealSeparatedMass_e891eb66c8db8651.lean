import Q484.JointCrystal.PairRealMassN7
open Q484.JointCrystal
set_option maxHeartbeats 1800000
theorem Q484.JointCrystal.pairRealSeparatedMassN7 :
    ∀ {L F V ι : Type} [Field L] [NumberField L]
      [Field F] [NumberField F] [Algebra L F] [Fintype V]
      (τ : F →ₐ[ℚ] ℂ) (q : ι → MvPolynomial V L)
      {R T : ℝ} (prec : ℝ) (hr : 50 ≤ R) (ht : 1 ≤ T)
      (hv : (Fintype.card V : ℝ) ≤ R) (H : ℕ),
    let M := ⌈T⌉₊
    let D := ((1+1) * (1+1+2) + 2) * (M+1)
    let price := Real.exp (((↑(1+1:ℕ):ℝ) * (3 + Real.log 1) + 2) * M) *
      Real.exp (0 * prec) + 2
    (∀ u, (q u).totalDegree ≤ D) →
    (∀ u (ψ : L →+* ℂ) j, ‖ψ ((q u).coeff j)‖ ≤ price) →
    T * R^2 * (1 + (⌈R^2⌉₊ : ℝ) * Real.log 2) ≤ H * Real.log 2 →
    (∀ u, (q u).totalDegree ≤ D) ∧
    (∀ u, (∑ j ∈ (q u).support, ‖τ (algebraMap L F ((q u).coeff j))‖) ≤
      (2 : ℝ)^(H - ⌈R^2⌉₊ * D)) ∧
    H - ⌈R^2⌉₊ * D + ⌈R^2⌉₊ * D = H := by
  intro L F V ι _ _ _ _ _ _ τ q R T prec hr ht hv H M D price hd hc budget
  have mass := (pairRealMassN7 τ q prec hr ht hv H hd hc budget).2
  have ht0 : 0 ≤ T := by linarith
  have hm : (M : ℝ) ≤ 2*T := by
    unfold M
    linarith [Nat.ceil_lt_add_one ht0]
  have hd30 : (D : ℝ) ≤ 30*T := by
    unfold D
    push_cast
    linarith
  have hdR : (D : ℝ) ≤ T*R^2 :=
    hd30.trans (by nlinarith [mul_le_mul_of_nonneg_left (show 30 ≤ R^2 by nlinarith) ht0])
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : ⌈R^2⌉₊ * D ≤ H := by
    have hh : (⌈R^2⌉₊ : ℝ) * D ≤ H := by
      apply le_of_mul_le_mul_right _ hlog
      have hmul := mul_le_mul_of_nonneg_right hdR
        (show 0 ≤ (⌈R^2⌉₊ : ℝ) * Real.log 2 by positivity)
      linarith only [hmul,budget,show 0 ≤ T*R^2 by positivity]
    exact_mod_cast hh
  refine ⟨hd, ?_, Nat.sub_add_cancel hle⟩
  intro u
  apply le_of_mul_le_mul_right _ (show 0 < ((2:ℝ)^⌈R^2⌉₊)^D by positivity)
  rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hle]
  simpa only [pow_mul] using mass u
