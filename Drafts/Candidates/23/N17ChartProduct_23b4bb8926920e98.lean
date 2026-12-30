import Q484.HeightFull.ChosenManyPsiSeries
import Q484.HeightFull.ChosenTotalPower
import Q484.HeightFull.ChosenManyPowerChart

namespace Q484.HeightGrid
open Q484.Signed.Direct Q484.Crystal MvPolynomial
open scoped Classical
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency true

theorem n17ChartProduct : ∀ {I J F K α : Type} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [Fintype I] [Fintype J] [DecidableEq J]
    [Fintype (Q484.Crystal.Col I J)] [DecidableEq (Q484.Crystal.Col I J)]
    [Nonempty (Q484.HeightGrid.MarkParam I J)]
    {d : ℕ} (e : Fin d ≃ Q484.Crystal.Col I J) (row col : J → I)
    (g₂ : Q484.Signed.Direct.PsiAxis I → F) (n₀ : ℕ) (u : I → PowerSeries F)
    {L : Q484.Signed.Direct.PsiAxis I → Type} (axis : Sigma L ≃ J)
    (S : Finset α) (p : α → MvPolynomial (Unit × Q484.Height.MarkedProjection.P L) F)
    (x : Q484.HeightGrid.ChosenGenerator I J → F) (c : I → F)
    (φ : F →+* K) (z : Q484.HeightGrid.MarkParam I J → K) (cut : ℕ),
    let U := Q484.Signed.Direct.psiManyChartSeries (fun i => g₂ (.inl i)) n₀ row col u axis
    let T := ∏ i ∈ S, U (p i)
    let b := Q484.HeightGrid.chosenManyPowerChart (φ ∘ x) (φ (n₀ : F)) (φ ∘ g₂)
      (fun i t => Q484.HeightGrid.shearMatrix row col z t (e i))
    let ψ := MvPolynomial.eval₂Hom φ z
    T = U (∏ i ∈ S, p i) ∧
    ∀ k : Fin d → ℕ,
      ψ (Q484.HeightGrid.jetCut
        ((Q484.HeightGrid.chosenPsiSeries e row col
          (Q484.Signed.Direct.chosenManyGeneratorField (n₀ : F) g₂) x
          (Q484.HeightGrid.chosenTotalTerms T) (Q484.HeightGrid.chosenTotalCoeff T)
          Q484.HeightGrid.chosenTotalIndex k).layer c) cut) =
        ∑ h ∈ Finset.range (cut + 1),
          MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
            (MvPolynomial.aeval b (MvPolynomial.map ψ (Q484.HeightGrid.chosenTotalMap c
              (PowerSeries.coeff h (U (∏ i ∈ S, p i)))))) := by
  intro I J F K α _ _ _ _ _ _ _ _ _ _ d e row col g₂ n₀ u L axis S p x c φ z cut U T b ψ
  have hprod : T = U (∏ i ∈ S, p i) := by
    simp only [T, U, psiManyChartSeries, psiTotal, psiChartPoly, map_prod]
  refine ⟨hprod, ?_⟩
  intro k
  rw [hprod]
  unfold jetCut
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro h _
  exact chosenTotalPower e row col (chosenManyGeneratorField (n₀ : F) g₂) x
    (U (∏ i ∈ S, p i))
    (psiManyChartSeries_hom (fun i => g₂ (.inl i)) n₀ row col u axis (∏ i ∈ S, p i))
    c k φ z b (chosenManyPowerChart_origin _ _ _ _)
    (chosenManyPowerODE φ (φ ∘ x) (n₀ : F) g₂ (fun i t => shearMatrix row col z t (e i))) h

end Q484.HeightGrid
