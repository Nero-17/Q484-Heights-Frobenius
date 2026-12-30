import Mathlib

open NumberField
open scoped NumberField
set_option maxHeartbeats 2400000

theorem Q484.n22RelativeRowScale :
∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    (v : NumberField.FinitePlace K) (w : NumberField.FinitePlace F)
    [w.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal]
    (M P N : ℕ) (d : ℝ) (X : F) (coord : Fin 3 → F),
  let t : ℝ := ((w.maximalIdeal.asIdeal.ramificationIdx (NumberField.RingOfIntegers K) *
    w.maximalIdeal.asIdeal.inertiaDeg (NumberField.RingOfIntegers K) : ℕ) : ℝ)
  let L := fun b : ℕ => Real.log ((w (b : F))⁻¹)
  let B := fun b : ℕ => Real.log ((v (b : K))⁻¹)
  (∀ j, Real.log (max 1 (w (coord j))) ≤
    ((1+d)*L M + 2*d*L P) + (6*d)*(L N + Real.log (max 1 (w X))/2)) →
  0 < t ∧ (∀ b : ℕ, L b = t * B b) ∧
    ∀ j, Real.log (max 1 ((w (coord j)) ^ t⁻¹)) ≤
      ((1+d)*B M + 2*d*B P) + (6*d)*(B N + Real.log (max 1 ((w X) ^ t⁻¹))/2) := by
  intro K F _ _ _ _ _ v w _ M P N d X coord t L B row
  have ht : 0 < t := by
    dsimp only [t]
    exact_mod_cast Nat.mul_pos (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 K))
      (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 K))
  have hb (b : ℕ) : L b = t * B b := by
    have H := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap
      v.maximalIdeal w.maximalIdeal (b : K)
    have hw : FinitePlace.equivHeightOneSpectrum.symm w.maximalIdeal = w :=
      FinitePlace.mk_maximalIdeal w
    have hv : FinitePlace.equivHeightOneSpectrum.symm v.maximalIdeal = v :=
      FinitePlace.mk_maximalIdeal v
    rw [hw, hv, map_natCast] at H
    dsimp only [L, B, t]
    rw [H, Real.log_inv, Real.log_pow, Real.log_inv, mul_neg]
  have hroot (z : F) :
      Real.log (max 1 ((w z) ^ t⁻¹)) = t⁻¹ * Real.log (max 1 (w z)) := by
    have hm := Real.rpow_max (x := (1 : ℝ)) (y := w z) zero_le_one
      (NonnegHomClass.apply_nonneg w z) (inv_pos.mpr ht).le
    rw [Real.one_rpow] at hm
    rw [← hm, Real.log_rpow (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  refine ⟨ht, hb, ?_⟩
  intro j
  rw [hroot, hroot]
  have hj := row j
  rw [hb M, hb P, hb N] at hj
  apply (mul_le_mul_iff_right₀ ht).mp
  calc
    _ = Real.log (max 1 (w (coord j))) := by rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    _ ≤ _ := hj
    _ = _ := by field_simp; ring

#print axioms Q484.n22RelativeRowScale
