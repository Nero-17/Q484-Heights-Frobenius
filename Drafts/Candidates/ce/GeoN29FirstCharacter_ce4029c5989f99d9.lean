import Mathlib

namespace Q484.Height.GeoN29

theorem firstCharacter {E D L : Type} [Field E] [DivisionRing D] [Field L]
    [Algebra ℚ E] [Algebra ℚ D] [Algebra ℚ L]
    (dimE : Module.finrank ℚ E = 2) (ι : E →ₐ[ℚ] D)
    (R : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) L) (u : E) (hu : u ≠ 0)
    (a : L) (diag : R (ι u) = Matrix.diagonal ![a, -a]) :
    ∃ (τ : E →ₐ[ℚ] L) (τ₀ : E →ₐ[ℚ] ↥(algebraicClosure ℚ L)),
      (∀ x : E, (τ₀ x : L) = τ x) ∧ τ u = a ∧ τ u ≠ -τ u ∧
      ∀ x : E, R (ι x) 0 0 = τ x ∧ R (ι x) 1 0 = 0 := by
  have nz : a ≠ 0 := by
    intro h
    have hz : R (ι u) = 0 := by
      rw [diag, h]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply]
    exact hu (ι.injective (R.injective (by simpa using hz : R (ι u) = R (ι 0))))
  have sep : a ≠ -a := by
    intro eq
    have two : (2 : L) ≠ 0 := by
      have hh := (algebraMap ℚ L).injective.ne (by norm_num : (2 : ℚ) ≠ 0)
      simpa using hh
    apply nz
    apply (mul_eq_zero.mp (show (2 : L) * a = 0 from by
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.mp eq)).resolve_left two
  have lower (x : E) : R (ι x) 1 0 = 0 := by
    have comm : R (ι x) * R (ι u) = R (ι u) * R (ι x) := by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm x u]
    rw [diag] at comm
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) L => M 1 0) comm
    have he : R (ι x) 1 0 * a = -a * R (ι x) 1 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply] using h
    by_contra hx
    exact sep (mul_left_cancel₀ hx (he.trans (mul_comm _ _)))
  let f : E →+* L :=
    { toFun := fun x => R (ι x) 0 0
      map_zero' := by simp
      map_one' := by simp
      map_add' := by intros; simp
      map_mul' := by
        intro x y
        simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, lower] }
  have hf : f.comp (algebraMap ℚ E) = algebraMap ℚ L := Subsingleton.elim _ _
  let τ : E →ₐ[ℚ] L := { f with commutes' := fun q => DFunLike.congr_fun hf q }
  letI : FiniteDimensional ℚ E := FiniteDimensional.of_finrank_pos
    (by omega : 0 < Module.finrank ℚ E)
  have mem (x : E) : τ x ∈ algebraicClosure ℚ L :=
    (map_mem_algebraicClosure_iff τ).mpr
      (mem_algebraicClosure_iff.mpr (Algebra.IsAlgebraic.isAlgebraic x))
  let τ₀ : E →ₐ[ℚ] ↥(algebraicClosure ℚ L) :=
    { toFun := fun x => ⟨τ x, mem x⟩
      map_one' := Subtype.ext (map_one τ)
      map_zero' := Subtype.ext (map_zero τ)
      map_add' := fun x y => Subtype.ext (map_add τ x y)
      map_mul' := fun x y => Subtype.ext (map_mul τ x y)
      commutes' := fun q => by
        apply Subtype.ext
        have rat : algebraMap ℚ L =
            (algebraMap (↥(algebraicClosure ℚ L)) L).comp
              (algebraMap ℚ (↥(algebraicClosure ℚ L))) := Subsingleton.elim _ _
        exact (τ.commutes q).trans (DFunLike.congr_fun rat q) }
  have value : τ u = a := by
    change R (ι u) 0 0 = a
    rw [diag]
    simp
  exact ⟨τ, τ₀, fun _ => rfl, value, by rwa [value], fun x => ⟨rfl, lower x⟩⟩

end Q484.Height.GeoN29
