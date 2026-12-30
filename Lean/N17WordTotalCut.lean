import Q484.Mixed.SeriesProduct
import Q484.HeightGrid.JetTail

namespace Q484.HeightGrid
open Q484.Mixed MvPolynomial

theorem n17WordTotalCut {F V K α : Type} [Field F] [NormedField K]
    [CompleteSpace K] [IsUltrametricDist K] [DecidableEq α]
    (S : Finset α) (P : α → ℕ → MvPolynomial V F) (A₁ : ℕ)
    (degree : ∀ i ∈ S, ∀ h, (P i h).totalDegree ≤ h) :
    let Q := jetCut (seriesProduct S P) A₁
    Q.totalDegree ≤ A₁ ∧
    ∀ (φ : MvPolynomial V F →+* K) (a : α → K) (B : α → ℝ),
      (∀ i ∈ S, 0 ≤ B i) →
      (∀ i ∈ S, HasSum (fun h => φ (P i h)) (a i)) →
      (∀ i ∈ S, ∀ h : ℕ, ‖φ (P i h)‖ ≤ B i * (1 / 2 : ℝ)^h) →
      φ Q = (∑ h ∈ Finset.range (A₁ + 1),
        ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset ↥S) h,
          ∏ i : ↥S, φ (P i (k i))) ∧
      ‖(∏ i ∈ S, a i) - φ Q‖ ≤ (∏ i ∈ S, B i) * (1 / 2 : ℝ)^(A₁ + 1) := by
  intro Q
  constructor
  · simpa only [Nat.add_zero] using
      (jetCut_degree (seriesProduct S P) A₁ 0 (fun h _ => by
        simpa only [Nat.add_zero] using seriesProduct_degree S P degree h))
  intro φ a B hB hs hb
  constructor
  · change φ (jetCut (seriesProduct S P) A₁) = _
    unfold jetCut
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro h _
    rw [seriesProduct_sum S P h, map_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [map_prod]
  · obtain ⟨sum, bound⟩ := seriesProduct_hasSum S P φ a B hs hb
    exact (jetCut_error IsUltrametricDist.norm_add_le_max (seriesProduct S P) φ A₁
      (∏ i ∈ S, B i) (1 / 2 : ℝ) (Finset.prod_nonneg hB) (by norm_num)
      (by norm_num) bound _ sum).1

end Q484.HeightGrid
