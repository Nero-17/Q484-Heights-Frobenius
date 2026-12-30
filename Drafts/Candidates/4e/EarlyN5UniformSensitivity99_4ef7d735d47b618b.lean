import Q484.Smooth.WaveTransfer
namespace Q484.Smooth
set_option maxHeartbeats 2000000
theorem earlyN5UniformSensitivity99 {I S Ω : Type} [Fintype I]
    (k K n c : ℕ) (a b D L B E δ cap : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ D) (hB : 0 ≤ B)
    (he : 0 ≤ E) (he1 : E ≤ 1) (hδ : δ ≤ 1)
    (Θ old new : S → Matrix I I ℂ) (x y : Ω → ℂ)
    (hm : ∀ s i j, ‖Θ s i j - (Θ s + new s - old s) i j‖ ≤
      (n : ℝ)^2 * a * b * ((1 : ℝ) * K * (max 1 ((c : ℝ) * (L+D*E)))^K * D) * E)
    (hx : ∀ l, entryApprox (B+δ) δ (x l) (y l)) :
    let sensitivity := (n : ℝ)^2 * a * b * ((1 : ℝ) * K * (max 1 ((c : ℝ) * (L+D)))^K * D)
    let loss := max ((Fintype.card I : ℝ)^k * (k+1 : ℕ) * (B+1)^k) sensitivity
    let M := max 1 (max cap ((Fintype.card I : ℝ) * (B+loss*2)))
    1 ≤ B+1 ∧ 0 ≤ sensitivity ∧
    (∀ s i j, ‖new s i j - old s i j‖ ≤ sensitivity * E) ∧
    (∀ l, entryApprox (B+1) δ (x l) (y l)) ∧
    (∀ e : ℝ, 0 ≤ e → e ≤ 1 → (Fintype.card I : ℝ) * (B + loss * (e+δ)) ≤ M) := by
  intro sensitivity loss M
  have hs : 0 ≤ sensitivity := by unfold sensitivity; positivity
  refine ⟨by linarith, hs, ?_, ?_, ?_⟩
  · intro s i j
    rw [norm_sub_rev, show old s i j - new s i j =
      Θ s i j - (Θ s + new s - old s) i j by rw [Matrix.sub_apply, Matrix.add_apply]; abel]
    refine (hm s i j).trans ?_
    unfold sensitivity
    have hbase : max 1 ((c : ℝ) * (L+D*E)) ≤ max 1 ((c : ℝ) * (L+D)) :=
      max_le_max le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_of_le_one_right hd he1) _) (by positivity))
    have hpow := pow_le_pow_left₀ (show 0 ≤ max 1 ((c : ℝ) * (L+D*E)) from
      le_trans zero_le_one (le_max_left _ _)) hbase K
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hd)
      (by positivity)) he
  · intro l
    have h : B+δ ≤ B+1 := by linarith
    exact ⟨(hx l).1.trans h, (hx l).2.1.trans h, (hx l).2.2⟩
  · intro e _ he'
    have hl : 0 ≤ loss := hs.trans (le_max_right _ _)
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_left (show e+δ ≤ 2 by linarith) hl) B) (by positivity))
      ((le_max_right _ _).trans (le_max_right _ _))
end Q484.Smooth
