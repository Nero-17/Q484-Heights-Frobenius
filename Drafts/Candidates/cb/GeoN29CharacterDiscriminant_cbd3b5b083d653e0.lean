import Mathlib

namespace Q484.Height.GeoN29

theorem characterDiscriminant {E L : Type} [Field E] [Field L]
    [Algebra ℚ E] [Algebra ℚ L] (τ : E →ₐ[ℚ] L) (σ : E ≃+* E)
    (u : E) (c : ℚ) (neg : σ u = -u) (hc : c ≠ 0)
    (square : u ^ 2 = algebraMap ℚ E c) :
    τ u * τ (σ u) = algebraMap ℚ L (-c) ∧
    τ u * τ (σ u) ≠ 0 ∧
    (τ u + τ (σ u)) ^ 2 - 4 * (τ u * τ (σ u)) =
      algebraMap ℚ L (4 * c) ∧
    (τ u - τ (σ u)) ^ 2 = algebraMap ℚ L (4 * c) ∧
    (τ u + τ (σ u)) ^ 2 - 4 * (τ u * τ (σ u)) ≠ 0 ∧
    τ u ≠ τ (σ u) := by
  have image : τ u ^ 2 = algebraMap ℚ L c := by
    rw [← map_pow, square, τ.commutes]
  have conjugate : τ (σ u) = -τ u := by rw [neg, map_neg]
  have product : τ u * τ (σ u) = algebraMap ℚ L (-c) := by
    rw [conjugate, mul_neg, ← pow_two, image, map_neg]
  have nonzero : algebraMap ℚ L (4 * c) ≠ 0 :=
    (map_ne_zero (algebraMap ℚ L)).mpr (mul_ne_zero (by norm_num) hc)
  have disc : (τ u + τ (σ u)) ^ 2 - 4 * (τ u * τ (σ u)) =
      algebraMap ℚ L (4 * c) := by
    rw [product, conjugate, add_neg_cancel, map_mul, map_neg]
    norm_num
  have difference : (τ u - τ (σ u)) ^ 2 = algebraMap ℚ L (4 * c) := by
    rw [← disc]
    ring
  refine ⟨product, product.trans_ne ((map_ne_zero (algebraMap ℚ L)).mpr (neg_ne_zero.mpr hc)),
    disc, difference, disc.trans_ne nonzero, ?_⟩
  intro eq
  apply nonzero
  rw [← difference, eq, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]

end Q484.Height.GeoN29
