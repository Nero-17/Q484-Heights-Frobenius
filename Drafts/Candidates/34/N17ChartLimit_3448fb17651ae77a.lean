import Q484.SignedFull.DirectPsiManyTotalChartSum
import Q484.HeightFull.ChosenTotalProduct
import Q484.HeightGrid.JetTail

namespace Q484.Signed.Direct
open Q484.HeightGrid
open scoped Classical
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency true

theorem n17ChartLimit : ∀ {I J F L α : Type} [Field F] [CharZero F] [NormedField L] [CharZero L]
    [CompleteSpace L] [IsUltrametricDist L] [DecidableEq α]
    [Fintype I] [Fintype J] [DecidableEq J] [Fintype (Q484.Crystal.Col I J)]
    [DecidableEq (Q484.Crystal.Col I J)] [Nonempty (Q484.HeightGrid.MarkParam I J)]
    {d : ℕ} (e : Fin d ≃ Q484.Crystal.Col I J) (row col : J → I) (n : ℕ)
    (g₂ : Q484.Signed.Direct.PsiAxis I → F) (x : Q484.HeightGrid.ChosenGenerator I J → F)
    (c : I → F) (φ : F →+* L) (z : Q484.HeightGrid.MarkParam I J → L)
    (u : I → PowerSeries F) {K : Q484.Signed.Direct.PsiAxis I → Type} (axis : Sigma K ≃ J)
    (S : Finset α) (p : α → MvPolynomial (Unit × Q484.Height.MarkedProjection.P K) F)
    (a : α → MvPowerSeries (Fin d) L) (k : Fin d → ℕ) (cut : ℕ)
    (B r : ℝ) (hB : 0 ≤ B) (hr : 0 ≤ r) (hr1 : r < 1),
    let b := Q484.HeightGrid.chosenManyPowerChart (φ ∘ x) (φ (n:F)) (φ ∘ g₂)
      (fun i s => Q484.HeightGrid.shearMatrix row col z s (e i))
    let ψ := (MvPolynomial.aeval b).toRingHom.comp
      ((MvPolynomial.map (MvPolynomial.eval₂Hom φ z)).comp (Q484.HeightGrid.chosenTotalMap c))
    let R := fun i => Q484.Signed.Direct.psiManyChartSeries (fun j => g₂ (.inl j)) n row col u axis (p i)
    let T := ∏ i ∈ S, R i
    let A := (Q484.HeightGrid.chosenPsiSeries e row col (Q484.Signed.Direct.chosenManyGeneratorField (n:F) g₂)
      x (Q484.HeightGrid.chosenTotalTerms T) (Q484.HeightGrid.chosenTotalCoeff T)
      Q484.HeightGrid.chosenTotalIndex k).layer c
    let value := MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k) (∏ i ∈ S, a i)
    (∀ i ∈ S, Q484.HeightGrid.chosenTotalSums (PowerSeries.map ψ (R i)) (a i)) →
    (∀ h, (PowerSeries.coeff h T).IsHomogeneous h) →
    (∀ h, ‖MvPolynomial.eval₂Hom φ z (A h)‖ ≤ B * r ^ h) →
    HasSum (fun h => MvPolynomial.eval₂Hom φ z (A h)) value ∧
    ‖value - MvPolynomial.eval₂Hom φ z (Q484.HeightGrid.jetCut A cut)‖ ≤ B * r ^ (cut + 1) ∧
    ‖value‖ ≤ B := by
  intro I J F L α _ _ _ _ _ _ _ _ _ _ _ _ _ d e row col n g₂ x c φ z u K axis
  intro S p a k cut B r hB hr hr1 b ψ R T A value hs hom bound
  have many (s : Finset α) (h : ∀ i ∈ s, chosenTotalSums (PowerSeries.map ψ (R i)) (a i)) :
      chosenTotalSums (PowerSeries.map ψ (∏ i ∈ s, R i)) (∏ i ∈ s, a i) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa using chosenTotalSums.C (1 : MvPowerSeries (Fin d) L)
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, map_mul]
      exact (h i (Finset.mem_insert_self i s)).mul
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
  have hsum : HasSum (fun h => MvPolynomial.eval₂Hom φ z (A h)) value :=
    chosenManyPowerSum e row col (n : F) g₂ x T hom c k φ z (∏ i ∈ S, a i) (many S hs)
  exact ⟨hsum, jetCut_error IsUltrametricDist.norm_add_le_max A
    (MvPolynomial.eval₂Hom φ z) cut B r hB hr hr1.le bound value hsum⟩

end Q484.Signed.Direct
