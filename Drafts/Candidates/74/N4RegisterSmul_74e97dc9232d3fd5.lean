import Q484.Criterion.RegisterModel

namespace Q484.Criterion

theorem RegisterModel.smul :
∀ {Core Rep : Type} [Fintype Core] [DecidableEq Core] [Fintype Rep] [DecidableEq Rep]
  {H m N s copies digits width newDigits : ℕ} {cap budget tol newCap : ℝ}
  {sample : Matrix (Q484.Smooth.sliceWords m s × Q484.Smooth.sliceEndpoint H m N s)
    (Q484.Smooth.sliceEndpoint H m N s) ℂ},
  Q484.Criterion.RegisterModel Core Rep H m N s copies digits width cap budget tol sample →
  ∀ (z : ℂ) (S : ℝ), 1 ≤ S → ‖z‖ ≤ S → 0 ≤ tol → digits ≤ newDigits →
    S * (2 : ℝ)^digits ≤ (2 : ℝ)^newDigits → S * cap ≤ newCap →
    Q484.Criterion.RegisterModel Core Rep H m N s copies newDigits width newCap budget
      (S * tol) (z • sample) := by
  intro Core Rep _ _ _ _ H m N s copies digits width newDigits cap budget tol newCap sample reg z S hS hz htol hd hp hc
  obtain ⟨blocks, change, right, left, model, hb, hr, hch, hright, hleft, he, hm⟩ := reg
  have hS0 : 0 ≤ S := zero_le_one.trans hS
  have pad : 2 / (2 : ℝ)^newDigits ≤ S * (2 / (2 : ℝ)^digits) :=
    (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd)).trans
        (le_mul_of_one_le_left (by positivity) hS)
  have grow {x y : ℂ} (hx : EntryRange digits cap x) (hy : ‖y‖ ≤ S * ‖x‖) :
      EntryRange newDigits newCap y := by
    constructor
    · exact (add_le_add hy pad).trans (by
        rw [← mul_add]
        exact (mul_le_mul_of_nonneg_left hx.1 hS0).trans hc)
    · exact hy.trans ((mul_le_mul_of_nonneg_left hx.2 hS0).trans hp)
  refine ⟨blocks, change, right, z • left, z • model, ?_, hr, hch, ?_, ?_, ?_, ?_⟩
  · intro j b h i l
    exact grow (hb j b h i l) (le_mul_of_one_le_left (norm_nonneg _) hS)
  · intro i l
    exact grow (hright i l) (le_mul_of_one_le_left (norm_nonneg _) hS)
  · intro i l
    apply grow (hleft i l)
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  · intro i l
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, norm_mul]
    exact (mul_le_mul_of_nonneg_left (he i l) (norm_nonneg z)).trans
      (mul_le_mul_of_nonneg_right hz htol)
  · intro j
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply, hm j]

end Q484.Criterion
