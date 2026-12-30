import Mathlib

namespace Q484.Height.GeoN29
open Polynomial

theorem rationalGenerator {O E D : Type} [Ring O] [Field E] [DivisionRing D]
    [Algebra ℚ E] [Algebra ℚ D] (j : O →+* D) (inj : Function.Injective j)
    (ι : E →ₐ[ℚ] D) (π₀ : O) (α u : E) (same : j π₀ = ι α)
    (ns : ∀ n : ℤ, π₀ ≠ (n : O)) (b c : ℤ)
    (rel : π₀ ^ 2 + (b : O) * π₀ + (c : O) = 0)
    (coords : ∃ r s : ℚ, α = algebraMap ℚ E r + algebraMap ℚ E s * u) :
    (∀ q : ℚ, ι α ≠ algebraMap ℚ D q) ∧
    ∃ r s : ℚ, u = algebraMap ℚ E r + algebraMap ℚ E s * α := by
  have irrational (q : ℚ) : ι α ≠ algebraMap ℚ D q := by
    intro hq
    have eq : j π₀ = algebraMap ℚ D q := same.trans hq
    have root : q ^ 2 + (b : ℚ) * q + (c : ℚ) = 0 := by
      apply (algebraMap ℚ D).injective
      simpa only [map_add, map_pow, map_mul, map_intCast, map_zero, eq] using congrArg j rel
    have hi : IsIntegral ℤ q := by
      refine ⟨X ^ 2 + C b * X + C c, ?_, ?_⟩
      · rw [add_assoc]
        exact monic_X_pow_add degree_linear_lt
      · change aeval q (X ^ 2 + C b * X + C c) = 0
        simp only [map_add, map_pow, map_mul, aeval_X, aeval_C]
        exact root
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
    apply ns n
    apply inj
    rw [eq, ← hn]
    simp
  refine ⟨irrational, ?_⟩
  obtain ⟨r, s, h⟩ := coords
  have hs : s ≠ 0 := by
    intro hz
    apply irrational r
    rw [h, hz, map_zero, zero_mul, add_zero, ι.commutes]
  have hne : algebraMap ℚ E s ≠ 0 :=
    fun he => hs ((algebraMap ℚ E).injective (he.trans (map_zero _).symm))
  refine ⟨-r / s, s⁻¹, ?_⟩
  rw [h, map_div₀, map_neg, map_inv₀]
  field_simp
  <;> ring

end Q484.Height.GeoN29
