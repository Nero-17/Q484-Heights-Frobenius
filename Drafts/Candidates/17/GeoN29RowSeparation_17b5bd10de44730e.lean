import Mathlib

namespace Q484.Height.GeoN29

theorem rowSeparation : ∀ {E D K H : Type} [Field E] [Algebra ℚ E] [DivisionRing D] [Algebra ℚ D]
    [Field K] [CharZero K] [AddCommGroup H] [Module K H]
    (ι : E →ₐ[ℚ] D) (α u : E) (r s : ℚ) (a : K)
    (coord : α = algebraMap ℚ E r + algebraMap ℚ E s * u)
    (irrational : ∀ q : ℚ, ι α ≠ algebraMap ℚ D q)
    (sep : a ≠ -a)
    (d w : Module.Basis (Fin 2) K H) (Y : Matrix (Fin 2) (Fin 2) K)
    (rows : Matrix.vecMul (w.repr (d 0)) Y = (algebraMap ℚ K r + algebraMap ℚ K s * a) • w.equivFun (d 0) ∧
      Matrix.vecMul (w.repr (d 1)) Y = (algebraMap ℚ K r - algebraMap ℚ K s * a) • w.equivFun (d 1)),
    (∀ i, w.equivFun (d i) ≠ 0) ∧
    algebraMap ℚ K r + algebraMap ℚ K s * a ≠ algebraMap ℚ K r - algebraMap ℚ K s * a ∧
    ∀ c : K, Y ≠ c • (1 : Matrix (Fin 2) (Fin 2) K) := by
  intro E D K H _ _ _ _ _ _ _ _ ι α u r s a coord irrational sep d w Y rows
  have nz (i : Fin 2) : w.equivFun (d i) ≠ 0 := by
    intro h
    exact d.ne_zero i (w.equivFun.injective (h.trans (map_zero w.equivFun).symm))
  have hs : s ≠ 0 := by
    intro h
    apply irrational r
    rw [coord, h, map_zero, zero_mul, add_zero, ι.commutes]
  have hsK : algebraMap ℚ K s ≠ 0 :=
    fun h => hs ((algebraMap ℚ K).injective (h.trans (map_zero _).symm))
  have different : algebraMap ℚ K r + algebraMap ℚ K s * a ≠
      algebraMap ℚ K r - algebraMap ℚ K s * a := by
    intro h
    rw [sub_eq_add_neg, ← mul_neg] at h
    exact sep (mul_left_cancel₀ hsK (add_left_cancel h))
  refine ⟨nz, different, ?_⟩
  intro c eq
  obtain ⟨first, second⟩ := rows
  rw [eq, Matrix.vecMul_smul, Matrix.vecMul_one] at first second
  apply different
  exact ((smul_left_injective K (nz 0)) first).symm.trans
    ((smul_left_injective K (nz 1)) second)

end Q484.Height.GeoN29
