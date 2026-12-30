import Mathlib

namespace Q484.Height.GeoN34

theorem embedding {E D L V : Type} [Field E] [DivisionRing D] [Field L]
    [AddCommGroup V] [Module L V]
    [Algebra ℚ E] [Algebra ℚ D] [Algebra ℚ L]
    (τ : E →ₐ[ℚ] L) (ι : E →ₐ[ℚ] D) :
    letI : Algebra ℚ (Module.End L V) := Algebra.compHom (Module.End L V) (algebraMap ℚ L); ∀ (ρ : D →ₐ[ℚ] Module.End L V)
    (u : E) (c : ℚ) (hu : u ≠ 0) (hs : u ^ 2 = algebraMap ℚ E c),
    τ u ≠ -(τ u) ∧ ∀ x : V, ρ (ι u) (ρ (ι u) x) = (τ u) ^ 2 • x :=
  letI : Algebra ℚ (Module.End L V) := Algebra.compHom (Module.End L V) (algebraMap ℚ L); fun ρ u c hu hs => by
    constructor
    · intro h
      have ht : (2 : L) ≠ 0 := by
        have hn := (algebraMap ℚ L).injective.ne (by norm_num : (2 : ℚ) ≠ 0)
        simpa using hn
      have hz : (2 : L) * τ u = 0 := by
        rw [two_mul]
        exact eq_neg_iff_add_eq_zero.mp h
      exact hu (τ.injective (((mul_eq_zero.mp hz).resolve_left ht).trans (map_zero τ).symm))
    · intro x
      have hmap : algebraMap ℚ (Module.End L V) =
          (algebraMap L (Module.End L V)).comp (algebraMap ℚ L) := Subsingleton.elim _ _
      have he : ρ (ι u) ^ 2 = algebraMap L (Module.End L V) (τ u ^ 2) := by
        rw [← map_pow, ← map_pow, hs, ι.commutes, ρ.commutes, hmap, RingHom.comp_apply,
          ← map_pow, hs, τ.commutes]
      rw [pow_two] at he
      have hx := congrArg (fun f : Module.End L V => f x) he
      simpa only [Module.End.mul_apply, Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply, Module.End.one_apply] using hx

end Q484.Height.GeoN34
