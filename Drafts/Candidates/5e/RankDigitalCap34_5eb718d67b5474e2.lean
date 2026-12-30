import Mathlib

namespace Q484.SingleCrystal

theorem digitalBudgetOneLeCap34 (dim M bits : ℕ)
    (bound scaleBound waveTerm rankTerm loss coreBound cap : ℝ)
    (hb : 0 ≤ bound) (hs : 0 ≤ scaleBound)
    (hw : 0 ≤ waveTerm) (hr : 0 ≤ rankTerm) (hl : 0 ≤ loss) (hc : 0 ≤ coreBound)
    (hbudget : ((dim : ℝ) * bound + 1)^2 *
      ((waveTerm + rankTerm + loss) + scaleBound * (2^M + 2 / (2 : ℝ)^bits) +
        (2^M + 2 / (2 : ℝ)^bits)) + coreBound ≤ cap) : 1 ≤ cap := by
  apply le_trans _ hbudget
  apply le_add_of_le_of_nonneg _ hc
  have hdim : (1 : ℝ) ≤ (dim : ℝ) * bound + 1 :=
    le_add_of_nonneg_left (by positivity)
  have hpow : (1 : ℝ) ≤ (2 : ℝ)^M := one_le_pow₀ (by norm_num)
  apply one_le_mul_of_one_le_of_one_le (one_le_pow₀ hdim)
  apply le_add_of_nonneg_of_le (by positivity)
  exact le_add_of_le_of_nonneg hpow (by positivity)

#print axioms digitalBudgetOneLeCap34
end Q484.SingleCrystal
