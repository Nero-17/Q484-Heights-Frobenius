import Q484.HeightFull.ChosenTotalIndex
import Q484.HeightFull.ChosenManyPsiSeries

namespace Q484.Signed.Direct
open Q484.HeightGrid
open scoped Classical
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency true

theorem n17DirectionProduct : ∀ {I J F α : Type} [Field F] [CharZero F] [DecidableEq α]
    [Nonempty (Q484.HeightGrid.MarkParam I J)] (g₂ : I → F) (n₀ : ℕ) (row col : J → I)
    (u : I → PowerSeries F) {K : Q484.Signed.Direct.PsiAxis I → Type} (e : Sigma K ≃ J)
    (S : Finset α) (p : α → MvPolynomial (Unit × Q484.Height.MarkedProjection.P K) F)
    (c : I → F) (cut : ℕ),
    let T := ∏ i ∈ S, Q484.Signed.Direct.psiManyChartSeries g₂ n₀ row col u e (p i)
    (∀ h, (PowerSeries.coeff h T).IsHomogeneous h) ∧
    Q484.HeightGrid.chosenPsiCut (Q484.HeightGrid.chosenTotalTerms T) (Q484.HeightGrid.chosenTotalCoeff T) Q484.HeightGrid.chosenTotalIndex c cut =
      ∑ h ∈ Finset.range (cut + 1),
        ∑ l ∈ Finset.piAntidiag (Finset.univ : Finset ↥S) h,
          ∏ i : ↥S, Q484.HeightGrid.chosenTotalMap c
            (PowerSeries.coeff (l i) (Q484.Signed.Direct.psiManyChartSeries g₂ n₀ row col u e (p i))) := by
  intro I J F α _ _ _ _ g₂ n₀ row col u K e S p c cut T
  let R := fun i => psiManyChartSeries g₂ n₀ row col u e (p i)
  have expand (h : ℕ) :
      PowerSeries.coeff h T =
        ∑ l ∈ Finset.piAntidiag (Finset.univ : Finset ↥S) h,
          ∏ i : ↥S, PowerSeries.coeff (l i) (R i) := by
    change PowerSeries.coeff h (∏ i ∈ S, R i) = _
    rw [← Finset.prod_attach S R]
    change PowerSeries.coeff h (∏ i : ↥S, R i) = _
    rw [PowerSeries.coeff_prod]
    refine Finset.sum_bij (fun l _ => (l : ↥S → ℕ)) ?_ ?_ ?_ ?_
    · intro l hl
      simpa [Finset.mem_piAntidiag] using (Finset.mem_finsuppAntidiag.mp hl).1
    · intro l _ r _ hEq
      exact DFunLike.coe_injective hEq
    · intro l hl
      refine ⟨Finsupp.equivFunOnFinite.symm l, ?_, ?_⟩
      · simpa [Finset.mem_finsuppAntidiag, Finset.mem_piAntidiag] using hl
      · exact Finsupp.equivFunOnFinite.apply_symm_apply l
    · intro l _
      rfl
  have hom (h : ℕ) : (PowerSeries.coeff h T).IsHomogeneous h := by
    rw [expand h]
    apply MvPolynomial.IsHomogeneous.sum
    intro l hl
    have total : ∑ i : ↥S, l i = h := by
      simpa [Finset.mem_piAntidiag] using hl
    have hp := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset ↥S)
      (fun i => PowerSeries.coeff (l i) (R i)) l
      (fun i _ => psiManyChartSeries_hom g₂ n₀ row col u e (p i) (l i))
    rw [total] at hp
    exact hp
  refine ⟨hom, ?_⟩
  rw [chosenTotalCut T hom c cut]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [expand h, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_prod]
  rfl

end Q484.Signed.Direct
