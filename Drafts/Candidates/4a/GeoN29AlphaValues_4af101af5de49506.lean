import Mathlib

namespace Q484.Height.GeoN29

theorem alphaValues : ∀ {E K : Type} [Field E] [Algebra ℚ E] [Field K] [Algebra ℚ K]
    (τ : E →ₐ[ℚ] K) (σ : E ≃+* E) (u α : E) (r s : ℚ) (a : K)
    (coord : α = algebraMap ℚ E r + algebraMap ℚ E s * u)
    (neg : σ u = -u) (value : τ u = a),
    algebraMap ℚ K r + algebraMap ℚ K s * a = τ α ∧
    algebraMap ℚ K r - algebraMap ℚ K s * a = τ (σ α) := by
  intro E K _ _ _ _ τ σ u α r s a coord neg value
  have fixQ (q : ℚ) : σ (algebraMap ℚ E q) = algebraMap ℚ E q := by
    simp
  constructor
  · rw [coord, map_add, map_mul, τ.commutes, τ.commutes, value]
  · rw [coord, map_add σ, map_mul σ, fixQ, fixQ, neg, map_add τ, map_mul τ,
      τ.commutes, τ.commutes, map_neg, value, mul_neg, sub_eq_add_neg]

end Q484.Height.GeoN29
