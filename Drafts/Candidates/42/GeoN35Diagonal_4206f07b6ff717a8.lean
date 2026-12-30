import Mathlib

namespace Q484.Height.GeoN35

theorem diagonal {E D L V : Type} [Field E] [DivisionRing D] [Field L]
    [AddCommGroup V] [Module L V]
    [Algebra ℚ E] [Algebra ℚ D] [Algebra ℚ L]
    (τ : E →ₐ[ℚ] L) (ι : E →ₐ[ℚ] D) :
    letI : Algebra ℚ (Module.End L V) := Algebra.compHom (Module.End L V) (algebraMap ℚ L); ∀ (ρ : D →ₐ[ℚ] Module.End L V)
    (σ : E ≃+* E) (u : E) (b : Module.Basis (Fin 2) L V)
    (neg : σ u = -u)
    (span : ∀ x : E, ∃ r s : ℚ, x = algebraMap ℚ E r + algebraMap ℚ E s * u)
    (e₀ : ρ (ι u) (b 0) = τ u • b 0)
    (e₁ : ρ (ι u) (b 1) = (-τ u) • b 1),
    ∀ x : E, ρ (ι x) (b 0) = τ x • b 0 ∧ ρ (ι x) (b 1) = τ (σ x) • b 1 :=
  letI : Algebra ℚ (Module.End L V) := Algebra.compHom (Module.End L V) (algebraMap ℚ L); fun ρ σ u b neg span e₀ e₁ => by
    have fixQ (r : ℚ) : σ (algebraMap ℚ E r) = algebraMap ℚ E r := by simp
    have hmap : algebraMap ℚ (Module.End L V) =
        (algebraMap L (Module.End L V)).comp (algebraMap ℚ L) := Subsingleton.elim _ _
    have scalar (r : ℚ) (v : V) :
        ρ (ι (algebraMap ℚ E r)) v = algebraMap ℚ L r • v := by
      rw [ι.commutes, ρ.commutes, hmap, RingHom.comp_apply]
      change (algebraMap L (Module.End L V) (algebraMap ℚ L r)) v = _
      rw [Algebra.algebraMap_eq_smul_one]
      rfl
    intro x
    obtain ⟨r, s, rfl⟩ := span x
    constructor
    · simp only [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply, scalar,
        e₀, τ.commutes, add_smul, mul_smul]
    · simp only [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply, scalar,
        e₁, fixQ, neg, map_neg, τ.commutes, add_smul, mul_smul]

end Q484.Height.GeoN35
