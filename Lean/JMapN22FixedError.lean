import Q484.AddChange.BaseConstants

namespace Q484.Crystal

theorem n22FixedError (K : Type) [Field K] [NumberField K]
    (err c : NumberField.FinitePlace K → ℝ) (C : ℝ)
    (s : Finset (NumberField.FinitePlace K))
    (outside : ∀ w, w ∉ s → err w ≤ 0 ∧ c w ≤ 1) :
    ∃ b : Kˣ, ∀ w : NumberField.FinitePlace K, ∀ n : ℝ,
      err w + (C / 2) * Real.log (max 1 (c w)) + (2 * C) * Real.log (n⁻¹) ≤
        max 0 (Real.log (w (b : K))) + (2 * C) * (-Real.log n) := by
  let e (w : NumberField.FinitePlace K) := err w + (C / 2) * Real.log (max 1 (c w))
  have hfin : ∀ᶠ w in Filter.cofinite, Real.exp (max 0 (e w)) = 1 := by
    have hout : ∀ᶠ w in Filter.cofinite, w ∉ s := s.finite_toSet.compl_mem_cofinite
    filter_upwards [hout] with w hw
    obtain ⟨he, hc⟩ := outside w hw
    simp [e, max_eq_left hc, max_eq_left he]
  obtain ⟨M, hM, h⟩ := Q484.AddChange.base_constants
    (fun w => Real.exp (max 0 (e w)))
    (fun w => Real.one_le_exp_iff.mpr (le_max_left _ _)) hfin
  have hm : (M : K) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  refine ⟨Units.mk0 ((M : K)⁻¹) (inv_ne_zero hm), ?_⟩
  intro w n
  rw [Real.log_inv]
  refine add_le_add ?_ (le_refl _)
  have hw : w ((M : K)⁻¹) = (w (M : K))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, inv_mul_cancel₀ hm, map_one]
  have hl := Real.log_le_log (Real.exp_pos _) (h w)
  rw [Real.log_exp, ← hw] at hl
  exact (le_max_right 0 (e w)).trans (hl.trans (le_max_right _ _))

end Q484.Crystal
