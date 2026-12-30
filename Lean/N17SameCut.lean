import Q484.Mixed.SeriesProduct
import Q484.HeightGrid.JetTail

namespace Q484.HeightGrid
open Q484.Mixed MvPolynomial
open scoped Classical

theorem n17SameCut : ∀ {F V α R B E : Type} [Field F] [DecidableEq α] [CommRing R] [CommRing B] [AddCommMonoid E]
    (S : Finset α) (P : α → ℕ → MvPolynomial V F) (A : ℕ)
    (degree : ∀ i ∈ S, ∀ h, (P i h).totalDegree ≤ h),
    let Q := Q484.HeightGrid.jetCut (Q484.Mixed.seriesProduct S P) A
    Q.totalDegree ≤ A ∧
    ∀ (specialize : MvPolynomial V F →+* R) (finalJet : R →+* B) (coordinate : B →+ E),
      coordinate (finalJet (specialize Q)) =
        ∑ h ∈ Finset.range (A + 1),
          ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset ↥S) h,
            coordinate (∏ i : ↥S, finalJet (specialize (P i (k i)))) := by
  intro F V α R B E _ _ _ _ _ S P A degree
  intro Q
  constructor
  · simpa only [Nat.add_zero] using
      (jetCut_degree (seriesProduct S P) A 0 (fun h _ => by
        simpa only [Nat.add_zero] using seriesProduct_degree S P degree h))
  intro specialize finalJet coordinate
  dsimp only [Q, jetCut]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro h _
  rw [seriesProduct_sum S P h, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [map_prod, map_prod]

end Q484.HeightGrid
