import Q484.HeightFull.ChosenTotalIndex
import Q484.HeightFull.ChosenPsiBounds

namespace Q484.HeightGrid
open Q484.Mixed Q484.Crystal Q484.Readout Q484.PositiveSection MvPolynomial
open scoped Classical
set_option maxHeartbeats 2400000
theorem n17DirectionCut : ∀ {F A I J : Type} [Field F] [Fintype A] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    [Nonempty (MarkParam I J)]
    (e : Fin d ≃ Col I J) (row col : J → I)
    (W : Col I J → A → MvPolynomial A F) (x : A → F)
    (P : ChosenTotalSeries I J A F)
    (hp : ∀ h, (PowerSeries.coeff h P).IsHomogeneous h)
    (c : I → F) (cut : ℕ) (k : Fin d → ℕ),
    let Q := ∑ h ∈ Finset.range (cut + 1), chosenTotalMap c (PowerSeries.coeff h P)
    let jet := chosenSymbolicJet (chosenMarkedField e row col W) Q (MvPolynomial.C ∘ x) k
    jet = jetCut ((chosenPsiSeries e row col W x (chosenTotalTerms P)
      (chosenTotalCoeff P) chosenTotalIndex k).layer c) cut ∧
    jet.totalDegree ≤ cut + ∑ i, k i := by
  intro F A I J instF instA d instJ decJ instCol decCol nonemptyMark e row col W x P hp c cut k
  let ι := algebraMap (MvPolynomial (MarkParam I J) F)
    (FractionRing (MvPolynomial (MarkParam I J) F))
  have hinj : Function.Injective ι := IsFractionRing.injective _ _
  have heval : MvPolynomial.eval₂Hom (ι.comp MvPolynomial.C) (fun j => ι (MvPolynomial.X j)) = ι := by
    ext <;> simp
  have h := chosenPsiJet_eval e row col W x (chosenTotalTerms P) (chosenTotalCoeff P)
    chosenTotalIndex c cut k (ι.comp MvPolynomial.C) (fun j => ι (MvPolynomial.X j))
  dsimp only at h
  rw [heval, chosenTotalCut P hp c cut] at h
  have hjet := (hinj h).symm
  refine ⟨hjet, ?_⟩
  change (chosenSymbolicJet (chosenMarkedField e row col W)
    (∑ h ∈ Finset.range (cut + 1), chosenTotalMap c (PowerSeries.coeff h P))
    (MvPolynomial.C ∘ x) k).totalDegree ≤ cut + ∑ i, k i
  rw [hjet]
  exact chosenPsiDegree e row col W x (chosenTotalTerms P) (chosenTotalCoeff P)
    chosenTotalIndex c cut k le_rfl

end Q484.HeightGrid
