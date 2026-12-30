import GeoN32EigenMatrix

namespace GeoN33Nonscalar

theorem nonscalarBasis {E D L V : Type} [Field E] [DivisionRing D] [Field L]
    [AddCommGroup V] [Module L V] [Nontrivial V]
    [Algebra ℚ E] [Algebra ℚ D] [Algebra ℚ L]
    (ι : E →ₐ[ℚ] D) (σ : E ≃+* E) (u : E) (j : D) :
    letI : Algebra ℚ (Module.End L V) := Algebra.compHom (Module.End L V) (algebraMap ℚ L); ∀ (ρ : D →ₐ[ℚ] Module.End L V) (a : L)
    (hu : u ≠ 0) (neg : σ u = -u) (hj : j ≠ 0)
    (swap : ∀ x : E, j * ι x = ι (σ x) * j)
    (hd : Module.finrank L V = 2)
    (hsq : ∀ x, ρ (ι u) (ρ (ι u) x) = (a ^ 2) • x) (hsep : a ≠ -a),
    (∀ c : L, ¬ ∀ x : V, ρ (ι u) x = c • x) ∧
    ∃ b : Module.Basis (Fin 2) L V,
      LinearMap.toMatrix b b (ρ (ι u)) = Matrix.diagonal ![a, -a] ∧
      ∀ r s : L, LinearMap.toMatrix b b (r • (LinearMap.id : V →ₗ[L] V) + s • ρ (ι u)) =
        Matrix.diagonal ![r + s * a, r - s * a] :=
  letI : Algebra ℚ (Module.End L V) := Algebra.compHom (Module.End L V) (algebraMap ℚ L); fun ρ a hu neg hj swap hd hsq hsep => by
    have hns : ∀ c : L, ¬ ∀ x : V, ρ (ι u) x = c • x := by
      intro c hc
      have comm : j * ι u = ι u * j := by
        apply ρ.injective
        rw [map_mul, map_mul]
        ext x
        change ρ j (ρ (ι u) x) = ρ (ι u) (ρ j x)
        rw [hc x, hc (ρ j x), map_smul]
      have eq : σ u = u := ι.injective (mul_right_cancel₀ hj ((swap u).symm.trans comm))
      have htwo : (2 : E) ≠ 0 := by
        have h := (algebraMap ℚ E).injective.ne (by norm_num : (2 : ℚ) ≠ 0)
        simpa using h
      apply hu
      apply (mul_eq_zero.mp (show (2 : E) * u = 0 from by
        rw [two_mul]
        exact eq_neg_iff_add_eq_zero.mp (eq.symm.trans neg))).resolve_left htwo
    exact ⟨hns, GeoN32EigenMatrix.eigenMatrix (ρ (ι u)) a hd hsq hsep hns⟩

end GeoN33Nonscalar
