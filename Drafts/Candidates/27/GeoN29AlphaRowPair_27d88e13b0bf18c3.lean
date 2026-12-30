import Mathlib

namespace Q484.Height.GeoN29

theorem alphaRowPair : ∀ {E D K H R : Type} [Field E] [Algebra ℚ E] [DivisionRing D]
    [Algebra ℚ D] [Field K] [CharZero K] [AddCommGroup H] [Module K H] [Ring R]
    (ι : E →ₐ[ℚ] D) (inclD : R →+* D) (β : R) (α : E) (chosen : inclD β = ι α)
    (P : Dᵐᵒᵖ →+* Module.End K H) (d w : Module.Basis (Fin 2) K H)
    (Y : Matrix (Fin 2) (Fin 2) K) (r s : ℚ) (a : K)
    (read : ∀ (x : H) (μ : K), P (MulOpposite.op (inclD β)) x = μ • x ↔
      Matrix.vecMul (w.repr x) Y = w.repr (μ • x))
    (columns : P (MulOpposite.op (ι α)) (d 0) = (algebraMap ℚ K r + algebraMap ℚ K s * a) • d 0 ∧
      P (MulOpposite.op (ι α)) (d 1) = (algebraMap ℚ K r - algebraMap ℚ K s * a) • d 1),
    Matrix.vecMul (w.repr (d 0)) Y = (algebraMap ℚ K r + algebraMap ℚ K s * a) • w.equivFun (d 0) ∧
    Matrix.vecMul (w.repr (d 1)) Y = (algebraMap ℚ K r - algebraMap ℚ K s * a) • w.equivFun (d 1) := by
  intro E D K H R _ _ _ _ _ _ _ _ _ ι inclD β α chosen P d w Y r s a read columns
  rw [chosen] at read
  have row (x : H) (μ : K) (hx : P (MulOpposite.op (ι α)) x = μ • x) :
      Matrix.vecMul (w.repr x) Y = μ • w.equivFun x := by
    exact ((read x μ).mp hx).trans (w.equivFun.map_smul μ x)
  exact ⟨row (d 0) _ columns.1, row (d 1) _ columns.2⟩

end Q484.Height.GeoN29
