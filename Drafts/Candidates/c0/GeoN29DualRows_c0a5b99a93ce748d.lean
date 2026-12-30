import Mathlib

namespace Q484.Height.GeoN29

theorem dualRows {K D H : Type} [Field K] [CharZero K] [Ring D] [Algebra ℚ D]
    [AddCommGroup H] [Module K H] (b : Module.Basis (Fin 2) K H)
    (p : Dᵐᵒᵖ →+* Module.End K H)
    (A : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) K)
    (rows : ∀ d : D, A d = (LinearMap.toMatrix b b (p (MulOpposite.op d))).transpose) :
    letI : Algebra ℚ (Module.End K (Module.Dual K H)) :=
      Algebra.compHom (Module.End K (Module.Dual K H)) (algebraMap ℚ K)
    ∃ ρ : D →ₐ[ℚ] Module.End K (Module.Dual K H),
      (∀ d : D, ρ d = Module.Dual.transpose (p (MulOpposite.op d))) ∧
      ∀ d : D, A d = LinearMap.toMatrix b.dualBasis b.dualBasis (ρ d) := by
  letI : Algebra ℚ (Module.End K (Module.Dual K H)) :=
    Algebra.compHom (Module.End K (Module.Dual K H)) (algebraMap ℚ K)
  let action : D →+* Module.End K (Module.Dual K H) :=
    { toFun := fun d => Module.Dual.transpose (p (MulOpposite.op d))
      map_one' := by
        rw [MulOpposite.op_one, map_one]
        rfl
      map_zero' := by
        rw [MulOpposite.op_zero, map_zero, map_zero]
      map_add' := by
        intro x y
        rw [MulOpposite.op_add, map_add, map_add]
      map_mul' := by
        intro x y
        rw [MulOpposite.op_mul, map_mul]
        rfl }
  let ρ : D →ₐ[ℚ] Module.End K (Module.Dual K H) :=
    { action with
      commutes' := by
        intro q
        have h : action.comp (algebraMap ℚ D) =
            algebraMap ℚ (Module.End K (Module.Dual K H)) := Subsingleton.elim _ _
        exact DFunLike.congr_fun h q }
  refine ⟨ρ, ?_, ?_⟩
  · intro d
    rfl
  intro d
  exact (rows d).trans (LinearMap.toMatrix_transpose (B₁ := b) (B₂ := b)
    (p (MulOpposite.op d))).symm

end Q484.Height.GeoN29
