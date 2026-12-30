import Q484.AddBounds.RealPower

namespace Q484.Crystal
open Filter

theorem n22ErrScale : ∀ (K : Type) [Field K] [NumberField K] (A I J : Type) [Finite A] [Fintype J]
    (P : J → A → MvPolynomial I K) (d : J → ℝ) (hd : ∀ j, 0 ≤ d j),
    let E := fun w : NumberField.FinitePlace K =>
      ∑ j, d j * Real.log (Q484.AddBounds.finiteEvalBound (P j) w)
    (∀ᶠ w in Filter.cofinite, E w = 0) ∧
    ∀ (w : NumberField.FinitePlace K) (t : ℝ), 0 < t →
    ∀ (L : Type) [NormedField L] [IsUltrametricDist L] [Algebra K L],
    (∀ z : K, ‖algebraMap K L z‖ = (w z) ^ t) →
    ∀ (a : J → A) (x : J → I → L), (∀ j i, ‖x j i‖ ≤ 1) →
    ∀ (err : ℝ), err ≤ ∑ j, d j * Real.log (max 1 ‖MvPolynomial.aeval (x j) (P j (a j))‖) →
    ∀ (coord : Fin 3 → ℝ) (shift penalty : ℝ),
    (∀ j, coord j / t ≤ err / t + shift + penalty) →
    err / t ≤ E w ∧ ∀ j, coord j / t ≤ E w + shift + penalty := by
  intro K _ _ A I J _ _ P d hd
  dsimp only
  constructor
  · have hu : ∀ j, ∀ᶠ w : NumberField.FinitePlace K in Filter.cofinite,
        Q484.AddBounds.finiteEvalBound (P j) w = 1 :=
      fun j => Q484.AddBounds.almost_finiteEvalBound (P j)
    filter_upwards [Filter.eventually_all.mpr hu] with w hw
    simp [hw]
  · intro w t ht L _ _ _ extending a x hx err herr coord shift penalty row
    have he : err / t ≤ ∑ j, d j * Real.log (Q484.AddBounds.finiteEvalBound (P j) w) := by
      apply (div_le_iff₀ ht).mpr
      rw [Finset.sum_mul]
      refine herr.trans (Finset.sum_le_sum ?_)
      intro j _
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hd j)
      have hB := (Q484.AddBounds.finiteEvalBound_spec (P j) w).1
      have hb := Q484.AddBounds.finite_eval_le_rpow (P j) w t ht L extending (a j) (x j) (hx j)
      have hl := Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
        (max_le (Real.one_le_rpow hB ht.le) hb)
      rw [Real.log_rpow (zero_lt_one.trans_le hB), mul_comm t] at hl
      exact hl
    exact ⟨he, fun j => (row j).trans (add_le_add_left (add_le_add_left he _) _)⟩

end Q484.Crystal
