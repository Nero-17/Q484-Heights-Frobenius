import Mathlib

namespace Q484.Height.GeoN39

theorem opWitness {E D : Type} [Field E] [DivisionRing D] [Algebra ℚ E] [Algebra ℚ D]
    (ι : E →ₐ[ℚ] D) (κ : E →ₐ[ℚ] Dᵐᵒᵖ) (σ : E ≃+* E) (j : D) (q : ℚ)
    (hk : ∀ x, κ x = MulOpposite.op (ι x)) (hj : j ≠ 0)
    (hs : ∀ x, MulOpposite.op j * MulOpposite.op (ι x) =
      MulOpposite.op (ι (σ x)) * MulOpposite.op j)
    (sq : j ^ 2 = algebraMap ℚ D q) :
    MulOpposite.op j ≠ 0 ∧
      (∀ x, MulOpposite.op j * κ x = κ (σ x) * MulOpposite.op j) ∧
      (MulOpposite.op j) ^ 2 = algebraMap ℚ Dᵐᵒᵖ q := by
  refine ⟨fun h => hj (congrArg MulOpposite.unop h), ?_, ?_⟩
  · intro x
    rw [hk x, hk (σ x)]
    exact hs x
  · rw [pow_two] at sq ⊢
    exact congrArg MulOpposite.op sq

end Q484.Height.GeoN39
