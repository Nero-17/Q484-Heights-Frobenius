import Mathlib

namespace Q484.Height.GeoN29

theorem frobFrame {L H D S C : Type} [Field L] [AddCommGroup H] [Module L H]
    [DivisionRing D] [Ring S]
    (w : Module.Basis (Fin 2) L H)
    (P : Dᵐᵒᵖ →+* Module.End L H) (inclD : S →+* D)
    (ρ : D → Matrix (Fin 2) (Fin 2) L)
    (rows : ∀ d, ρ d = (LinearMap.toMatrix w w (P (MulOpposite.op d))).transpose)
    (pull : C → Module.End L H) (c : C) (sF : S) (α : D)
    (nonzero : inclD sF ≠ 0)
    (actual : pull c = P (MulOpposite.op (inclD sF)))
    (U : Matrix (Fin 2) (Fin 2) L) (realize : U = ρ (inclD sF))
    (equivPower : ∀ g : H ≃ₗ[L] H, ∀ m : ℕ,
      (g ^ m).toLinearMap = (g.toLinearMap : Module.End L H) ^ m) :
    ∃ g : H ≃ₗ[L] H, g.toLinearMap = pull c ∧
      (∀ m : ℕ, (g ^ m).toLinearMap = pull c ^ m) ∧
      U = (LinearMap.toMatrix w w (pull c)).transpose ∧
      ρ α = (LinearMap.toMatrix w w (P (MulOpposite.op α))).transpose := by
  let inverse : Module.End L H := P (MulOpposite.op ((inclD sF)⁻¹))
  have left : inverse * pull c = 1 := by
    rw [actual]
    unfold inverse
    rw [← map_mul, ← MulOpposite.op_mul, mul_inv_cancel₀ nonzero,
      MulOpposite.op_one, map_one]
  have right : pull c * inverse = 1 := by
    rw [actual]
    unfold inverse
    rw [← map_mul, ← MulOpposite.op_mul, inv_mul_cancel₀ nonzero,
      MulOpposite.op_one, map_one]
  let g : H ≃ₗ[L] H :=
    { toLinearMap := pull c
      invFun := inverse
      left_inv := fun x => DFunLike.congr_fun left x
      right_inv := fun x => DFunLike.congr_fun right x }
  refine ⟨g, rfl, equivPower g, ?_, rows α⟩
  rw [actual, realize, rows]

end Q484.Height.GeoN29
