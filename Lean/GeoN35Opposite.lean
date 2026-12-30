import Mathlib

namespace Q484.Height.GeoN35

theorem pullbackMatrix {D L V : Type} [DivisionRing D] [Algebra ℚ D]
    [Field L] [Algebra ℚ L] [AddCommGroup V] [Module L V]
    [Algebra ℚ (Module.End L V)]
    (b : Module.Basis (Fin 2) L V) (ρ : Dᵐᵒᵖ →ₐ[ℚ] Module.End L V) :
    ∃ R : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) L,
      (∀ d : D, R d = (LinearMap.toMatrix b b (ρ (MulOpposite.op d))).transpose) ∧
      ∀ (d : D) (a : L),
        LinearMap.toMatrix b b (ρ (MulOpposite.op d)) = Matrix.diagonal ![a, -a] →
        R d = Matrix.diagonal ![a, -a] := by
  let f : D →+* Matrix (Fin 2) (Fin 2) L :=
    { toFun := fun d => (LinearMap.toMatrix b b (ρ (MulOpposite.op d))).transpose
      map_zero' := by simp
      map_one' := by simp [LinearMap.toMatrix_one]
      map_add' := by
        intro x y
        rw [MulOpposite.op_add, map_add, map_add, Matrix.transpose_add]
      map_mul' := by
        intro x y
        rw [MulOpposite.op_mul, map_mul, LinearMap.toMatrix_mul, Matrix.transpose_mul] }
  have e : f.comp (algebraMap ℚ D) = algebraMap ℚ (Matrix (Fin 2) (Fin 2) L) :=
    Subsingleton.elim _ _
  let R : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) L :=
    { f with commutes' := fun q => DFunLike.congr_fun e q }
  refine ⟨R, fun _ => rfl, ?_⟩
  intro d a hd
  change (LinearMap.toMatrix b b (ρ (MulOpposite.op d))).transpose = _
  rw [hd, Matrix.diagonal_transpose]

end Q484.Height.GeoN35
