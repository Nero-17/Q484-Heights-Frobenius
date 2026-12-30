import Q484.PositiveSection.Cutoff
namespace Q484.PositiveSection
open MeasureTheory

theorem n6FrameGlobalL2 :
open MeasureTheory in
∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (χ : ℝ → ℝ) (A η B G : ℝ) (M : ℕ),
    0 ≤ A → 0 < η → 0 ≤ B → 0 ≤ G →
    (∀ t, deriv χ t ≠ 0 → η ≤ t ∧ t ≤ 2 * η) →
    (∀ t, ‖deriv χ t‖ ≤ A * η⁻¹) →
    ∀ (h f W : X → ℝ), (∀ x, 0 ≤ h x) →
    AEStronglyMeasurable W μ →
    (∀ x, η ≤ h x → h x ≤ 2 * η → |f x| ≤ G) →
    (∀ x, |W x| ≤ B * (‖deriv χ (h x)‖ * h x ^ M * |f x|)) →
    Integrable (fun x => (W x)^2) μ ∧
    (∀ x, h x < η ∨ 2 * η < h x → W x = 0) ∧
    Real.sqrt (∫ x, (W x)^2 ∂μ) ≤
      (Real.sqrt (μ.real Set.univ) * B * A) * η⁻¹ * (2 * η)^M * G := by
  intro X _ μ _ χ A η B G M ha he hb hg hs hd h f W hh hm hf hw
  have hz (x : X) (hx : deriv χ (h x) = 0) : W x = 0 := by
    have hz₀ := hw x
    rw [hx, norm_zero, zero_mul, zero_mul, mul_zero] at hz₀
    exact abs_eq_zero.mp (le_antisymm hz₀ (abs_nonneg _))
  let C := B * (A * η⁻¹ * (2 * η)^M * G)
  have hc : 0 ≤ C := by unfold C; positivity
  have bound (x : X) : |W x| ≤ C := by
    by_cases hx : deriv χ (h x) = 0
    · rw [hz x hx, abs_zero]; exact hc
    obtain ⟨hl,hu⟩ := hs _ hx
    exact (hw x).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul (hd _) (pow_le_pow_left₀ (hh x) hu M)
        (pow_nonneg (hh x) M) (by positivity)) (hf x hl hu) (abs_nonneg _) (by positivity)) hb)
  have sq (x : X) : W x ^ 2 ≤ C ^ 2 := by
    rw [← sq_abs (W x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (bound x) _
  have ci : Integrable (fun _ : X => C ^ 2) μ := integrable_const _
  have wi : Integrable (fun x => W x ^ 2) μ :=
    ci.mono_nonneg (by simpa only [pow_two, Pi.mul_def] using hm.mul hm)
      (Filter.Eventually.of_forall fun x => sq_nonneg _) (Filter.Eventually.of_forall sq)
  refine ⟨wi,?_,?_⟩
  · intro x hx
    apply hz
    by_contra hn
    exact hx.elim (not_lt_of_ge (hs _ hn).1) (not_lt_of_ge (hs _ hn).2)
  · have hi := Real.sqrt_le_sqrt (integral_mono wi ci sq)
    rw [integral_const, smul_eq_mul, Real.sqrt_mul (by positivity), Real.sqrt_sq hc] at hi
    exact hi.trans_eq (by unfold C; ring)

end Q484.PositiveSection
