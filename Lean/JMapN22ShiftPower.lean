import Mathlib

namespace Q484.Crystal

theorem n22ShiftPower (K : Type) [Field K] [NumberField K]
    (M : WeierstrassCurve K) (w : NumberField.FinitePlace K)
    (t : ℝ) (ht : 0 < t) (L : Type) [NormedField L] [Algebra K L]
    (extending : ∀ z : K, ‖algebraMap K L z‖ = (w z) ^ t) :
    Real.log (max 1 ‖algebraMap K L (M.b₂ / 12)‖) =
      t * Real.log (max 1 (w (M.b₂ / 12))) ∧
    Real.log (max 1 ‖algebraMap K L (M.b₂ / 12)‖) / t =
      Real.log (max 1 (w (M.b₂ / 12))) := by
  have shift : Real.log (max 1 ‖algebraMap K L (M.b₂ / 12)‖) =
      t * Real.log (max 1 (w (M.b₂ / 12))) := by
    rw [extending]
    rcases le_total (w (M.b₂ / 12)) 1 with h | h
    · rw [max_eq_left (Real.rpow_le_one (NonnegHomClass.apply_nonneg w _) h ht.le),
        max_eq_left h, Real.log_one, mul_zero]
    · rw [max_eq_right (Real.one_le_rpow h ht.le), max_eq_right h,
        Real.log_rpow (zero_lt_one.trans_le h)]
  refine ⟨shift, (div_eq_iff ht.ne').mpr ?_⟩
  rw [shift, mul_comm t]

end Q484.Crystal
