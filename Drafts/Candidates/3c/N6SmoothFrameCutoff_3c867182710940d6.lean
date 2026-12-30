import Q484.PositiveSection.Affine
namespace Q484.PositiveSection
open Filter
open scoped Topology
theorem n6SmoothFrameCutoff :
∃ A : ℝ, 0 ≤ A ∧ ∀ η : ℝ, 0 < η →
  ∃ χ : ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n χ) ∧
    (∀ t : ℝ, 0 ≤ χ t ∧ χ t ≤ 1) ∧
    (∀ t : ℝ, t ≤ η → χ t = 0) ∧
    (∀ t : ℝ, 2 * η ≤ t → χ t = 1) ∧
    (∀ t : ℝ, deriv χ t ≠ 0 → η ≤ t ∧ t ≤ 2 * η) ∧
    (∀ t : ℝ, ‖deriv χ t‖ ≤ A * η⁻¹) ∧
    ∀ {K B I : Type} [Field K] [Algebra K ℂ] [CommRing B] [Algebra K B] [Fintype I]
      (coord : I → B),
      let cut := fun φ : B →ₐ[K] ℂ => (χ ‖frame coord φ‖ : ℂ)
      (∀ φ, ‖frame coord φ‖ ≤ η → cut φ = 0) ∧
      (∀ φ, 2 * η ≤ ‖frame coord φ‖ → cut φ = 1) ∧
      ∀ (M : ℕ) (G : ℝ), 0 ≤ G → ∀ f : (B →ₐ[K] ℂ) → ℂ,
        (∀ φ, η ≤ ‖frame coord φ‖ → ‖frame coord φ‖ ≤ 2 * η → ‖f φ‖ ≤ G) →
        ∀ φ, ‖deriv χ (‖frame coord φ‖)‖ * ‖frame coord φ‖ ^ M * ‖f φ‖ ≤
          A * η⁻¹ * (2 * η) ^ M * G := by
  have hs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hs.continuous_deriv le_rfl).continuousOn
  have hpos : 0 ≤ A := (norm_nonneg _).trans (hA 0 ⟨le_rfl,zero_le_one⟩)
  refine ⟨A,hpos,?_⟩
  intro η hη
  let χ : ℝ → ℝ := fun t => Real.smoothTransition (t / η - 1)
  have hz : ∀ t, t ≤ η → χ t = 0 := by
    intro t ht
    exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one hη).mpr ht))
  have ho : ∀ t, 2 * η ≤ t → χ t = 1 := by
    intro t ht
    apply Real.smoothTransition.one_of_one_le
    have hh : 2 ≤ t / η := (le_div_iff₀ hη).mpr ht
    linarith
  have supp : ∀ t, deriv χ t ≠ 0 → η ≤ t ∧ t ≤ 2 * η := by
    intro t ht
    constructor
    · by_contra! h
      have eq : χ =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
        (gt_mem_nhds h).mono fun y hy => hz y (le_of_lt hy)
      exact ht (eq.deriv_eq.trans (by simp))
    · by_contra! h
      have eq : χ =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
        (lt_mem_nhds h).mono fun y hy => ho y (le_of_lt hy)
      exact ht (eq.deriv_eq.trans (by simp))
  have bound : ∀ t, ‖deriv χ t‖ ≤ A * η⁻¹ := by
    intro t
    by_cases ht : deriv χ t = 0
    · rw [ht,norm_zero]; exact mul_nonneg hpos (inv_nonneg.mpr hη.le)
    obtain ⟨h₁,h₂⟩ := supp t ht
    have hmem : t / η - 1 ∈ Set.Icc (0 : ℝ) 1 := by
      have h₃ := (one_le_div hη).mpr h₁
      have h₄ : t / η ≤ 2 := (div_le_iff₀ hη).mpr h₂
      constructor <;> linarith
    have hd := ((hs.differentiable one_ne_zero (t / η - 1)).hasDerivAt).comp t
      (((hasDerivAt_id' t).div_const η).sub_const 1)
    change ‖deriv (Real.smoothTransition ∘ fun x : ℝ => x / η - 1) t‖ ≤ _
    rw [hd.deriv, norm_mul, one_div, Real.norm_of_nonneg (inv_nonneg.mpr hη.le)]
    exact mul_le_mul_of_nonneg_right (hA _ hmem) (inv_nonneg.mpr hη.le)
  refine ⟨χ,?_,fun t => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,
    hz,ho,supp,bound,?_⟩
  · intro n
    exact Real.smoothTransition.contDiff.comp ((contDiff_id.div_const η).sub contDiff_const)
  intro K B I _ _ _ _ _ coord cut
  refine ⟨fun φ h => by simp [cut,hz _ h],fun φ h => by simp [cut,ho _ h],?_⟩
  intro M G hG f hf φ
  by_cases ht : deriv χ (‖frame coord φ‖) = 0
  · rw [ht,norm_zero,zero_mul,zero_mul]
    positivity
  obtain ⟨h₁,h₂⟩ := supp _ ht
  exact mul_le_mul (mul_le_mul (bound _) (pow_le_pow_left₀ (norm_nonneg _) h₂ M)
    (by positivity) (by positivity)) (hf φ h₁ h₂) (norm_nonneg _) (by positivity)
end Q484.PositiveSection
