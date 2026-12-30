import GeoN25Trunc

namespace Q484.Height.GeoN25

theorem transportProduct {ι K : Type*} [NormedField K]
    (full : ι → K) (retained : ℕ → ι → K)
    (B r : ℝ) (hB : 1 ≤ B) (hr : 0 ≤ r) (hr1 : r < 1)
    (gauss : ∀ i, ‖full i‖ ≤ B)
    (tail : ∀ H i, ‖full i - retained H i‖ ≤ B * r ^ (H + 1))
    (s : Finset ι) (H : ℕ) :
    ‖(∏ i ∈ s, full i) - ∏ i ∈ s, retained H i‖ ≤
      ((s.card : ℝ) * B * (2 * B) ^ s.card) * r ^ (H + 1) := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have part (i : ι) : ‖retained H i‖ ≤ 2 * B := by
    have small : B * r ^ (H + 1) ≤ B :=
      mul_le_of_le_one_right hB0 (pow_le_one₀ hr hr1.le)
    calc
      ‖retained H i‖ = ‖full i - (full i - retained H i)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖full i‖ + ‖full i - retained H i‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (gauss i) ((tail H i).trans small)
      _ = 2 * B := (two_mul B).symm
  exact (tensorTail full (retained H) (2 * B) (B * r ^ (H + 1))
    (by linarith) (by positivity) (fun i => (gauss i).trans (by linarith))
    part (tail H) s).trans_eq (by ring)

end Q484.Height.GeoN25
