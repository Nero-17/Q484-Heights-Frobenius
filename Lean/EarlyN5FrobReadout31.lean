import EarlyN5WeightedPathReadout31

namespace Q484.Compression

theorem earlyN5FrobReadout31 {E : Type} [Fintype E] (x y : E → ℂ)
    (pathCost correctionCost : E → ℝ) (bound : ℝ)
    (h : ∀ e, ‖x e - y e‖ ≤ pathCost e + correctionCost e)
    (hbound : ∀ e, pathCost e + correctionCost e ≤ bound) (hb : 0 ≤ bound) :
    Real.sqrt (∑ e, ‖x e - y e‖ ^ 2) ≤ Real.sqrt (Fintype.card E) * bound := by
  have hs : (∑ e, ‖x e - y e‖ ^ 2) ≤ ∑ _e : E, bound ^ 2 := by
    refine Finset.sum_le_sum ?_
    intro e _
    exact pow_le_pow_left₀ (norm_nonneg _) ((h e).trans (hbound e)) 2
  refine (Real.sqrt_le_sqrt hs).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hb]

end Q484.Compression
