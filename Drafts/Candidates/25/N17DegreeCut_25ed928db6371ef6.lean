import Q484.Mixed.SeriesProduct
import Q484.HeightGrid.JetTail

namespace Q484.HeightGrid
open Q484.Mixed MvPolynomial
open scoped Classical

theorem n17DegreeCut : ∀ {F V W α : Type} [Field F] [DecidableEq α]
    (S : Finset α) (P : α → ℕ → MvPolynomial V F)
    (A J : ℕ) (φ : MvPolynomial V F →+* PowerSeries (MvPolynomial W F))
    (degree : ∀ i ∈ S, ∀ h, (P i h).totalDegree ≤ h)
    (jetDegree : ∀ i ∈ S, ∀ h ≤ A, ∀ d < J,
      (PowerSeries.coeff d (φ (P i h))).totalDegree ≤ h + d),
    let Q := Q484.HeightGrid.jetCut (Q484.Mixed.seriesProduct S P) A
    Q.totalDegree ≤ A ∧
    ∀ d < J,
      (PowerSeries.coeff d (φ Q)).totalDegree ≤ A + d ∧
      PowerSeries.coeff d (φ Q) =
        ∑ h ∈ Finset.range (A + 1),
          ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset ↥S) h,
            ∑ e ∈ Finset.piAntidiag (Finset.univ : Finset ↥S) d,
              ∏ i : ↥S, PowerSeries.coeff (e i) (φ (P i (k i))) := by
  intro F V W α _ _ S P A J φ degree jetDegree Q
  constructor
  · simpa only [Nat.add_zero] using
      (jetCut_degree (seriesProduct S P) A 0 (fun h _ => by
        simpa only [Nat.add_zero] using seriesProduct_degree S P degree h))
  intro d hd
  have expansion : PowerSeries.coeff d (φ Q) =
        ∑ h ∈ Finset.range (A + 1),
          ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset ↥S) h,
            ∑ e ∈ Finset.piAntidiag (Finset.univ : Finset ↥S) d,
              ∏ i : ↥S, PowerSeries.coeff (e i) (φ (P i (k i))) := by
    dsimp only [Q, jetCut]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl ?_
    intro h _
    rw [seriesProduct_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [map_prod, PowerSeries.coeff_prod]
    refine Finset.sum_bij (fun e _ => (e : ↥S → ℕ)) ?_ ?_ ?_ ?_
    · intro e he
      simpa [Finset.mem_piAntidiag] using (Finset.mem_finsuppAntidiag.mp he).1
    · intro e _ f _ hef
      exact DFunLike.coe_injective hef
    · intro e he
      refine ⟨Finsupp.equivFunOnFinite.symm e, ?_, ?_⟩
      · simpa [Finset.mem_finsuppAntidiag, Finset.mem_piAntidiag] using he
      · exact Finsupp.equivFunOnFinite.apply_symm_apply e
    · intro e _
      rfl
  refine ⟨?_, expansion⟩
  rw [expansion]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun h hh => ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun e he => ?_)
  have hA := Nat.le_of_lt_succ (Finset.mem_range.mp hh)
  have sk : (∑ i : ↥S, k i) = h := (Finset.mem_piAntidiag.mp hk).1
  have se : (∑ i : ↥S, e i) = d := (Finset.mem_piAntidiag.mp he).1
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ i : ↥S, (k i + e i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have ki : k i ≤ h := (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) hi).trans_eq sk
      have ei : e i ≤ d := (Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) hi).trans_eq se
      exact jetDegree i i.property (k i) (ki.trans hA) (e i) (ei.trans_lt hd)
    _ ≤ A + d := by rw [Finset.sum_add_distrib, sk, se]; exact Nat.add_le_add_right hA d

end Q484.HeightGrid
