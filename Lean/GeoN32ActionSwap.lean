import Mathlib

namespace Q484.Height.GeoN32

theorem actionSwap {E D L : Type} [Field E] [DivisionRing D] [Field L]
    [Algebra ℚ E] [Algebra ℚ D] [Algebra ℚ L]
    (k : Type) [Field k] [CharZero k] [Algebra k L]
    (ι : E →ₐ[ℚ] D) (σ : E ≃+* E) (u : E) (j : D)
    (ρ : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) L) (a : L) (q : ℚ)
    (swap : ∀ x : E, j * ι x = ι (σ x) * j) (neg : σ u = -u)
    (diag : ρ (ι u) = Matrix.diagonal ![a, -a])
    (sq : j ^ 2 = algebraMap ℚ D q) :
    ρ j * Matrix.diagonal ![a, -a] = Matrix.diagonal ![-a, a] * ρ j ∧
    ρ j * ρ j = algebraMap k L (q : k) • (1 : Matrix (Fin 2) (Fin 2) L) := by
  constructor
  · have e := congrArg ρ (swap u)
    rw [map_mul, map_mul, neg, map_neg, map_neg, diag] at e
    have hd : -Matrix.diagonal ![a, -a] = Matrix.diagonal ![-a, a] := by
      ext r s
      fin_cases r <;> fin_cases s <;> simp [Matrix.diagonal_apply]
    rw [hd] at e
    exact e
  · have hq : algebraMap ℚ L q = algebraMap k L (q : k) := by
      have h : algebraMap ℚ L = (algebraMap k L).comp (algebraMap ℚ k) :=
        Subsingleton.elim _ _
      rw [h, RingHom.comp_apply]
      have hk : algebraMap ℚ k = Rat.castHom k := Subsingleton.elim _ _
      rw [hk]
      rfl
    rw [← map_mul, ← pow_two, sq, ρ.commutes, ← hq]
    conv_lhs => rw [Algebra.algebraMap_eq_smul_one]
    ext r s
    simp only [Matrix.smul_apply, smul_eq_mul, Algebra.smul_def]

end Q484.Height.GeoN32
