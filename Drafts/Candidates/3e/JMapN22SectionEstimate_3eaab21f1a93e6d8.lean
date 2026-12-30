import Q484.AddBounds.Finite

namespace Q484.Crystal

theorem n22SectionEstimate (K : Type) [Field K] [NumberField K]
    (A I J : Type) [Finite A] [Fintype J]
    (P : J → A → MvPolynomial I K) (d : J → ℝ) (hd : ∀ j, 0 ≤ d j)
    (err : NumberField.FinitePlace K → ℝ)
    (charts : ∀ w : NumberField.FinitePlace K,
      ∃ (L : Type) (_ : NormedField L) (_ : IsUltrametricDist L) (_ : Algebra K L),
        (∀ z : K, ‖algebraMap K L z‖ = w z) ∧
        ∃ (a : J → A) (x : J → I → L), (∀ j i, ‖x j i‖ ≤ 1) ∧
          err w ≤ ∑ j, d j * Real.log (max 1 ‖MvPolynomial.aeval (x j) (P j (a j))‖)) :
    ∀ w, err w ≤ ∑ j, d j * Real.log (Q484.AddBounds.finiteEvalBound (P j) w) := by
  intro w
  obtain ⟨L, fieldL, ultraL, algebraL, extending, a, x, hx, hrow⟩ := charts w
  letI := fieldL
  letI := ultraL
  letI := algebraL
  refine hrow.trans (Finset.sum_le_sum ?_)
  intro j _
  apply mul_le_mul_of_nonneg_left _ (hd j)
  apply Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
  exact max_le (Q484.AddBounds.finiteEvalBound_spec (P j) w).1
    (Q484.AddBounds.finite_eval_le (P j) w L extending (a j) (x j) (hx j))

end Q484.Crystal
