import Q484.MixedSlots.ThreeGridSpecBoundN6

open Q484.ChartPhysical MvPolynomial
set_option maxHeartbeats 1800000
theorem Q484.ChartPhysical.u10DReadFixedDegree :
open Q484.ChartPhysical MvPolynomial in
∀ {Vars ι L K Ω : Type} [Fintype Vars] [Fintype ι] [Field L] [Field K] [Algebra L K] [Algebra L ℂ]
  (q : Ω → MvPolynomial (Vars ⊕ (ι × Fin 3)) L)
  (sz B D H R H₁ : ℕ) (radius : ℝ),
  (sz : ℝ) ≤ (2 : ℝ)^B → 1 ≤ radius → radius ≤ (2 : ℝ)^R →
  (∀ t, (q t).totalDegree ≤ D) →
  (∀ t, ∀ i ∈ (q t).support, ‖algebraMap L ℂ ((q t).coeff i)‖ ≤ (2:ℝ)^H) →
  D * Fintype.card (ι × Fin 3) + (D * Fintype.card (Vars ⊕ (ι × Fin 3)) + H + B * D) + R * D ≤ H₁ →
  ∀ (i : Vars → Fin sz) t (φ : K →ₐ[L] ℂ),
    let x := fun a => ((i a).val : ℤ)
    let p := threeGridManySpecializeN6 K x (q t)
    p.totalDegree ≤ D ∧ (∑ j ∈ p.support, ‖φ (p.coeff j)‖) * radius ^ D ≤ (2 : ℝ)^H₁ := by
  intro Vars ι L K Ω _ _ _ _ _ _ q sz B D H R H₁ radius hsz hr hrad hd hq hcost i t φ
  let x := fun a => ((i a).val : ℤ)
  have hx : ∀ a, ‖(x a : ℂ)‖ ≤ (2:ℝ)^B := by
    intro a
    have h : ((i a).val : ℝ) ≤ (sz : ℝ) := by exact_mod_cast (i a).isLt.le
    simpa [x] using h.trans hsz
  have hc : ∀ j ∈ (q t).support, ‖φ.toRingHom (algebraMap L K ((q t).coeff j))‖ ≤ (2:ℝ)^H := by
    intro j hj
    change ‖φ (algebraMap L K ((q t).coeff j))‖ ≤ _
    rw [φ.commutes]
    exact hq t j hj
  have hs := threeGridSpecBudgetN6 (R := 0) φ.toRingHom x (q t) hx (hd t) hc
  simp only [pow_zero, one_pow, mul_one, zero_mul, add_zero] at hs
  refine ⟨(threeGridSpecDegreeN6 (F := K) x (q t)).trans (hd t), ?_⟩
  have hmul := mul_le_mul hs (pow_le_pow_left₀ (zero_le_one.trans hr) hrad D)
    (pow_nonneg (zero_le_one.trans hr) D) (by positivity)
  rw [← pow_mul, ← pow_add] at hmul
  exact hmul.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hcost)
