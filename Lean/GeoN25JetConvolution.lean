import GeoN25TransportBound

namespace Q484.Height.GeoN25

theorem jetConvolution {ι α K : Type*} [NormedField K] [IsUltrametricDist K]
    (rows : Finset α) (factors : Finset ι)
    (full : α → ι → K) (retained : ℕ → α → ι → K)
    (B r : ℝ) (hB : 1 ≤ B) (hr : 0 ≤ r) (hr1 : r < 1)
    (gauss : ∀ a ∈ rows, ∀ i, ‖full a i‖ ≤ B)
    (tail : ∀ a ∈ rows, ∀ H i, ‖full a i - retained H a i‖ ≤ B * r ^ (H + 1))
    (H : ℕ) :
    ‖(∑ a ∈ rows, ∏ i ∈ factors, full a i) -
      ∑ a ∈ rows, ∏ i ∈ factors, retained H a i‖ ≤
      ((factors.card : ℝ) * B * (2 * B) ^ factors.card) * r ^ (H + 1) := by
  have hb : 0 ≤ B := zero_le_one.trans hB
  rw [← Finset.sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro a ha
  exact transportProduct (full a) (fun n => retained n a) B r hB hr hr1
    (gauss a ha) (tail a ha) factors H

end Q484.Height.GeoN25
