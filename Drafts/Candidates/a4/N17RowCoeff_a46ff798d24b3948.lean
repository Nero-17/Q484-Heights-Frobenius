import N17FinalRep
import N17LowCoeff
import Q484.JointCrystal.CurveBoxChartPoints

namespace Q484.HeightGrid
open scoped Classical

theorem n17RowCoeff : (
open scoped Classical in
∀ {F K V σ α I A D : Type} [Field F] [CharZero F] [Field K] [CharZero K]
    [Finite σ] [DecidableEq α] [LinearOrder I] [Fintype I]
    [AddCommGroup A] [AddCommGroup D] {d N : ℕ} [NeZero N]
    (idx : Fin d ≃ Q484.Crystal.Col I (Q484.Height.PairIndex I))
    (β₀ : Q484.Height.killedBy N D ≃+ ZMod N × ZMod N) (β : Q484.Height.killedBy N A ≃+ ZMod N × ZMod N)
    (Q poles : I → A) (φ : F →+* K) (S : Finset α)
    (P : α → ℕ → MvPolynomial V F) (cut J : ℕ)
    (g : (Fin d → ZMod N) → V → MvPowerSeries (Option σ) K),
    let keep := Q484.JointCrystal.curveBoxPointKeep idx β₀ β Q poles
    let U := fun x => Q484.CrystalFull.jetEval φ (g x)
      (Q484.HeightGrid.jetCut (Q484.Mixed.seriesProduct S P) cut)
    let row := fun x => if keep x then MvPowerSeries.truncTotal J (U x) else 0
    ∀ x : Fin d → ZMod N, ∀ m : Option σ →₀ ℕ,
      MvPowerSeries.coeff m (row x).toMvPowerSeries =
        if Q484.JointCrystal.curveBoxChartKeep idx (Q484.JointCrystal.curveBoxFailures β₀ β Q poles) x ∧ Finsupp.degree m < J then
          ∑ h ∈ Finset.range (cut + 1),
            ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset ↥S) h,
              MvPowerSeries.coeff m (∏ i : ↥S, Q484.CrystalFull.jetEval φ (g x) (P i (k i)))
        else 0) := by
  intro F K V σ α I A D _ _ _ _ _ _ _ _ _ _ d N _ idx β₀ β Q poles φ S P cut J g keep U row x m
  have hrep := n17FinalRep φ S P cut J g keep x
  have hchart : keep x ↔ Q484.JointCrystal.curveBoxChartKeep idx
      (Q484.JointCrystal.curveBoxFailures β₀ β Q poles) x :=
    Q484.JointCrystal.curveBoxPointKeep_iff idx β₀ β Q poles x
  split
  · next h =>
      exact n17LowCoeff φ (g x) S P cut J (row x).toMvPowerSeries
        (hrep.1 (hchart.mpr h.1)) m h.2
  · next h =>
      have hn : ¬ (keep x ∧ Finsupp.degree m < J) :=
        fun hk => h ⟨hchart.mp hk.1, hk.2⟩
      exact (hrep.2.2.1 m).trans (if_neg hn)

end Q484.HeightGrid
