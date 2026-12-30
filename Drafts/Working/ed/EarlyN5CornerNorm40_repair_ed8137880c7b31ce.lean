import Mathlib
import Mathlib.Analysis.CStarAlgebra.Matrix
attribute [instance] Matrix.instL2OpNormedAddCommGroup
attribute [instance] Matrix.instL2OpNormedSpace

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator

theorem earlyN5CornerNorm40 {Y Z : Type} [Fintype Y] [Fintype Z]
    [DecidableEq Y] [DecidableEq Z] (y : Y) (z : Z) :
    ∃ readout : Matrix (Y ⊕ Z) (Y ⊕ Z) ℂ →L[ℂ] ℂ,
      (∀ A, readout A = A (Sum.inl y) (Sum.inr z)) ∧ ‖readout‖ ≤ 1 := by
  let f : Matrix (Y ⊕ Z) (Y ⊕ Z) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun A => A (Sum.inl y) (Sum.inr z)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have h : ∀ A, ‖f A‖ ≤ 1 * ‖A‖ := by
    intro A
    let x : EuclideanSpace ℂ (Y ⊕ Z) := WithLp.toLp 2 (Pi.single (Sum.inr z) (1 : ℂ))
    have h₀ := (PiLp.norm_apply_le ((EuclideanSpace.equiv (Y ⊕ Z) ℂ).symm
      (A.mulVec x)) (Sum.inl y)).trans (A.l2_opNorm_mulVec x)
    change ‖(A.mulVec (Pi.single (Sum.inr z) (1 : ℂ))) (Sum.inl y)‖ ≤ ‖A‖ * ‖x‖ at h₀
    rw [Matrix.mulVec_single_one] at h₀
    change ‖A (Sum.inl y) (Sum.inr z)‖ ≤ 1 * ‖A‖
    simpa [x] using h₀
  exact ⟨f.mkContinuous 1 h, fun _ => rfl, f.mkContinuous_norm_le zero_le_one h⟩

end Q484.Compression
