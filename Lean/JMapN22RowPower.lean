import Mathlib

namespace Q484.Crystal

theorem n22RowPower (K : Type) [Field K] [NumberField K]
    (w : NumberField.FinitePlace K) (N : ℕ) (hN : 0 < N)
    (t : ℝ) (ht : 0 < t) (n c cExt err C : ℝ) (coord : Fin 3 → ℝ)
    (normN : n = (w (N : K)) ^ t)
    (shift : Real.log (max 1 cExt) = t * Real.log (max 1 c))
    (row : ∀ j, coord j ≤ err + (C / 2) * Real.log (max 1 cExt) +
      (2 * C) * Real.log (n⁻¹)) :
    ∀ j, coord j / t ≤ err / t + (C / 2) * Real.log (max 1 c) +
      (2 * C) * Real.log ((w (N : K))⁻¹) := by
  have h : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hn : w (N : K) ≠ 0 := by
    intro he
    have e := congrArg (fun x : K => w x) (mul_inv_cancel₀ h)
    simp only [map_mul, he, zero_mul, map_one] at e
    exact zero_ne_one e
  have hp : 0 < w (N : K) :=
    lt_of_le_of_ne (NonnegHomClass.apply_nonneg w _) hn.symm
  intro j
  apply (div_le_iff₀ ht).mpr
  refine (row j).trans ?_
  rw [shift, normN, Real.log_inv, Real.log_rpow hp, Real.log_inv]
  apply le_of_eq
  field_simp
  <;> ring

end Q484.Crystal
