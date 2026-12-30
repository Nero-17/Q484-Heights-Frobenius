import Q484.CrystalFull.JetEmbedded
import Q484.Mixed.SeriesProduct
import Q484.HeightGrid.JetTail
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.RingTheory.MvPowerSeries.Trunc

namespace Q484.HeightGrid

theorem n17FinalRep : ∀ {F K V σ α ι : Type} [Field F] [CharZero F] [Field K] [CharZero K]
    [Finite σ] [DecidableEq α] (φ : F →+* K) (S : Finset α)
    (P : α → ℕ → MvPolynomial V F) (A J : ℕ)
    (g : ι → V → MvPowerSeries (Option σ) K)
    (keep : ι → Prop) [DecidablePred keep],
    let Q := Q484.HeightGrid.jetCut (Q484.Mixed.seriesProduct S P) A
    let U := fun i => Q484.CrystalFull.jetEval φ (g i) Q
    let D := fun i => if keep i then MvPowerSeries.truncTotal J (U i) else 0
    ∀ i : ι,
      (keep i → (J : ENat) ≤ MvPowerSeries.order ((D i).toMvPowerSeries - U i)) ∧
      (¬ keep i → D i = 0) ∧
      (∀ m : Option σ →₀ ℕ, MvPowerSeries.coeff m (D i).toMvPowerSeries =
        if keep i ∧ Finsupp.degree m < J then MvPowerSeries.coeff m (U i) else 0) ∧
      (∀ T : MvPolynomial (Option σ) K,
        (∀ m : Option σ →₀ ℕ, J ≤ Finsupp.degree m → T.coeff m = 0) →
        ((J : ENat) ≤ MvPowerSeries.order (T.toMvPowerSeries - (if keep i then U i else 0)) ↔ T = D i)) := by
  intro F K V σ α ι _ _ _ _ _ _ φ S P A J g keep _ Q U D i
  have hc (m : Option σ →₀ ℕ) :
      (D i).coeff m = if keep i ∧ Finsupp.degree m < J then
        MvPowerSeries.coeff m (U i) else 0 := by
    by_cases hi : keep i
    · simp only [D, if_pos hi, hi, true_and, MvPowerSeries.coeff_truncTotal_eq_ite]
    · simp [D, hi]
  have ho : (J : ENat) ≤ MvPowerSeries.order
      ((D i).toMvPowerSeries - (if keep i then U i else 0)) := by
    apply MvPowerSeries.nat_le_order
    intro m hm
    rw [map_sub, sub_eq_zero]
    change (D i).coeff m = _
    rw [hc]
    by_cases hi : keep i <;> simp [hi, hm]
  refine ⟨fun hi => ?_, fun hi => ?_, fun m => hc m, ?_⟩
  · simpa only [if_pos hi] using ho
  · simp [D, hi]
  · intro T hT
    constructor
    · intro ht
      apply MvPolynomial.ext
      intro m
      by_cases hm : Finsupp.degree m < J
      · have hcast : (↑(Finsupp.degree m : ℕ) : ENat) < (J : ENat) := by exact_mod_cast hm
        exact (MvPowerSeries.coeff_eq_of_lt_order_sub (lt_of_lt_of_le hcast ht)).trans
          (MvPowerSeries.coeff_eq_of_lt_order_sub (lt_of_lt_of_le hcast ho)).symm
      · rw [hT m (le_of_not_gt hm), hc]
        simp [hm]
    · rintro rfl
      exact ho

end Q484.HeightGrid
