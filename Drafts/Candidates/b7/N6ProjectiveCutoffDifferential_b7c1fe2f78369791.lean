import Q484.Tubes.LogLipschitz
namespace Q484.Tubes
open CategoryTheory AlgebraicGeometry Q484.Tubes Q484.Geometry Q484.Readout Q484.Arch Q484.TangentBase Q484.Projection.ProjectiveChart Metric
open scoped CategoryTheory.MonObj Topology NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
open Filter
theorem n6ProjectiveCutoffDifferential :
∀ {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}
    {Idx : Type} [Fintype Idx]
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ},
    complexExponential E exp → ∀ {n : ℕ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (e : A.variety.left ⟶ space Idx K) (B : ℝ),
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (i : Idx) («η» A₁ : ℝ), 0 < «η» → 0 ≤ A₁ →
      ∀ χ : ℝ → ℝ, ContDiff ℝ 1 χ → (∀ u, ‖deriv χ u‖ ≤ A₁ * «η»⁻¹) →
        (∀ u, u ≤ «η» → χ u = 0) → (∀ u, 2 * «η» ≤ u → χ u = 1) →
        let H := fun z => projectiveNorm (projectPoint E e (exp (t.symm z))) i
        ∀ z ∈ closedBall (0 : Fin n → ℂ) (B + 1),
          ‖fderiv ℝ (χ ∘ H) z‖ ≤ A₁ * «η»⁻¹ * L ∧
          (fderiv ℝ (χ ∘ H) z ≠ 0 → «η» ≤ H z ∧ H z ≤ 2 * «η») ∧
          ∀ (M : ℕ) (G : ℝ), 0 ≤ G → ∀ v : ℂ, («η» ≤ H z → H z ≤ 2 * «η» → ‖v‖ ≤ G) →
            ‖fderiv ℝ (χ ∘ H) z‖ * H z ^ M * ‖v‖ ≤ A₁ * «η»⁻¹ * L * (2 * «η») ^ M * G := by
  intro K _ _ A E Idx _ exp hexp n t e B
  classical
  choose D hD using fun i => log_lipschitz hexp t e i
    (isCompact_closedBall (0 : Fin n → ℂ) (B + 2))
  let L : ℝ := ∑ i, (D i : ℝ)
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => (D i).coe_nonneg
  refine ⟨L,hL,?_⟩
  intro i «η» A₁ hη hA χ hs hd hz ho H z hzball
  have hn : closedBall (0 : Fin n → ℂ) (B + 2) ∈ 𝓝 z := by
    apply closedBall_mem_nhds_of_mem
    rw [mem_ball]
    exact lt_of_le_of_lt (mem_closedBall.mp hzball) (by linarith)
  have hc : ContinuousAt H z := (hD i).continuousOn.continuousAt hn
  have hl : LipschitzWith (⟨A₁ * «η»⁻¹, by positivity⟩ : ℝ≥0) χ :=
    lipschitzWith_of_nnNorm_deriv_le (hs.differentiable one_ne_zero) (fun u => hd u)
  have hb : ‖fderiv ℝ (χ ∘ H) z‖ ≤ A₁ * «η»⁻¹ * L := by
    have hi : (D i : ℝ) ≤ L := Finset.single_le_sum
      (f := fun j => (D j : ℝ)) (fun j _ => (D j).coe_nonneg) (Finset.mem_univ i)
    exact (norm_fderiv_le_of_lipschitzOn ℝ hn
      (hl.comp_lipschitzOnWith (hD i))).trans (mul_le_mul_of_nonneg_left hi (by positivity))
  have supp : fderiv ℝ (χ ∘ H) z ≠ 0 → «η» ≤ H z ∧ H z ≤ 2 * «η» := by
    intro hne
    constructor
    · by_contra! h
      have eq : χ ∘ H =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
        (hc.eventually (gt_mem_nhds h)).mono fun y hy => hz _ (le_of_lt hy)
      exact hne (eq.fderiv_eq.trans (by simp))
    · by_contra! h
      have eq : χ ∘ H =ᶠ[𝓝 z] fun _ => (1 : ℝ) :=
        (hc.eventually (lt_mem_nhds h)).mono fun y hy => ho _ (le_of_lt hy)
      exact hne (eq.fderiv_eq.trans (by simp))
  refine ⟨hb,supp,?_⟩
  intro M G hG v hv
  by_cases hzero : fderiv ℝ (χ ∘ H) z = 0
  · rw [hzero,norm_zero,zero_mul,zero_mul]
    positivity
  obtain ⟨h₁,h₂⟩ := supp hzero
  exact mul_le_mul (mul_le_mul hb (pow_le_pow_left₀ (hη.le.trans h₁) h₂ M)
    (pow_nonneg (hη.le.trans h₁) M) (by positivity)) (hv h₁ h₂) (norm_nonneg _) (by positivity)
end Q484.Tubes
