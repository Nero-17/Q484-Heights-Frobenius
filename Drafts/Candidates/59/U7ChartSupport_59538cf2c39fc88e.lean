import Q484.HeightFull.ChartArgument

namespace Q484.HeightGrid
open scoped Classical

theorem u7ChartSupport : ∀ {I J V F : Type} [Field F] (row col : J → I) (scale : ℕ)
    (idx : V → Option (Q484.Crystal.MarkIndex I J)) (P : MvPolynomial V F)
    (lift : F) (m : Q484.HeightGrid.MarkParam I J →₀ ℕ),
    let Z := Q484.HeightGrid.chartArgument row col scale
      (MvPolynomial.X : Q484.HeightGrid.MarkParam I J →
        MvPolynomial (Q484.HeightGrid.MarkParam I J) F) ∘ idx
    let expanded := ∑ d ∈ P.support, P.coeff d *
      (∏ i ∈ d.support, Z i ^ d i).coeff m
    (Q484.HeightGrid.chartSubstitution row col scale idx P).coeff m = expanded ∧
    (Q484.HeightGrid.chartSubstitution row col scale idx
      (P + MvPolynomial.C lift)).coeff m =
      expanded + (if m = 0 then lift else 0) := by
  classical
  intro I J V F _ row col scale idx P lift m Z expanded
  have h : (MvPolynomial.aeval Z P).coeff m = expanded := by
    conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
    unfold expanded
    apply Finset.sum_congr rfl
    intro d _
    rw [MvPolynomial.aeval_monomial]
    change (MvPolynomial.C (P.coeff d) * (∏ i ∈ d.support, Z i ^ d i)).coeff m = _
    exact MvPolynomial.coeff_C_mul _ _ _
  refine ⟨h, ?_⟩
  change (MvPolynomial.aeval Z (P + MvPolynomial.C lift)).coeff m = _
  rw [map_add, MvPolynomial.aeval_C]
  change (MvPolynomial.aeval Z P).coeff m +
    (MvPolynomial.C lift : MvPolynomial (Q484.HeightGrid.MarkParam I J) F).coeff m = _
  rw [h, MvPolynomial.coeff_C]
  by_cases hm : m = 0
  · simp [hm]
  · simp [hm, Ne.symm hm]

end Q484.HeightGrid
