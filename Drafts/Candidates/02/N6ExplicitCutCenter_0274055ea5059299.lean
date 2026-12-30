import Mathlib.Analysis.SpecialFunctions.SmoothTransition
namespace Q484.PositiveSection
open Filter
open scoped Topology
theorem n6ExplicitCutCenter :
∃ A : ℝ, 0 ≤ A ∧ ∀ η : ℝ, 0 < η →
  let χ := fun t : ℝ => Real.smoothTransition (η⁻¹ * (t - η))
  (∀ n : ℕ, ContDiff ℝ n χ) ∧
  (∀ t, deriv χ t = deriv Real.smoothTransition (η⁻¹ * (t - η)) * η⁻¹) ∧
  (∀ t, deriv χ t ≠ 0 → η ≤ t ∧ t ≤ 2 * η) ∧
  (∀ t, ‖deriv χ t‖ ≤ A * η⁻¹) ∧
  ∀ {g : ℕ} {X : Type} (normH : (Fin g → ℂ) → ℝ)
    (center : X → Fin g → ℂ) (den : X → ℂ),
    (∀ x, normH (center x) = ‖den x‖) →
    let cut := fun x => (χ ‖den x‖ : ℂ)
    (∀ x, cut x = (Real.smoothTransition (η⁻¹ * (normH (center x) - η)) : ℂ)) ∧
    (∀ x, ‖den x‖ ≤ η → cut x = 0) ∧
    (∀ x, 2 * η ≤ ‖den x‖ → cut x = 1) := by
  have hs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hs.continuous_deriv le_rfl).continuousOn
  have hpos : 0 ≤ A := (norm_nonneg _).trans (hA 0 ⟨le_rfl,zero_le_one⟩)
  refine ⟨A,hpos,?_⟩
  intro η hη χ
  have hz : ∀ t, t ≤ η → χ t = 0 := by
    intro t ht
    exact Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hη.le) (sub_nonpos.mpr ht))
  have ho : ∀ t, 2 * η ≤ t → χ t = 1 := by
    intro t ht
    exact Real.smoothTransition.one_of_one_le ((le_inv_mul_iff₀ hη).mpr (by linarith))
  have hd : ∀ t, deriv χ t = deriv Real.smoothTransition (η⁻¹ * (t - η)) * η⁻¹ := by
    intro t
    have hh := ((hs.differentiable one_ne_zero (η⁻¹ * (t - η))).hasDerivAt).comp t
      (((hasDerivAt_id' t).sub_const η).const_mul η⁻¹)
    change deriv (Real.smoothTransition ∘ (fun y : ℝ => η⁻¹ * (y - η))) t = _; simpa only [mul_one] using hh.deriv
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
  refine ⟨?_, hd, supp, ?_, ?_⟩
  · intro n
    exact Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))
  · intro t
    by_cases ht : deriv χ t = 0
    · rw [ht,norm_zero]
      exact mul_nonneg hpos (inv_nonneg.mpr hη.le)
    obtain ⟨hl,hu⟩ := supp t ht
    have hm : η⁻¹ * (t - η) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (inv_nonneg.mpr hη.le) (sub_nonneg.mpr hl),
        (inv_mul_le_iff₀ hη).mpr (by linarith)⟩
    rw [hd, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hη.le)]
    exact mul_le_mul_of_nonneg_right (hA _ hm) (inv_nonneg.mpr hη.le)
  · intro g X normH center den hden cut
    refine ⟨?_,?_,?_⟩
    · intro x
      rw [hden x]
    · intro x hx
      simp only [cut, hz _ hx, Complex.ofReal_zero]
    · intro x hx
      simp only [cut, ho _ hx, Complex.ofReal_one]
end Q484.PositiveSection
