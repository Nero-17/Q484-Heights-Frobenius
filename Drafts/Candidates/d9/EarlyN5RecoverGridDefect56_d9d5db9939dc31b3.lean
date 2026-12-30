import Mathlib

namespace Q484.Tensor

theorem earlyN5RecoverGridDefect56 {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (V : Matrix X Y ℂ) (A : Matrix Y X ℂ) (U W G E D P : Matrix Y Y ℂ)
    (old ideal : Matrix X X ℂ)
    (hav : A * V = 1) (huw : U * W = 1)
    (he : U * (G - E) * W = D + P)
    (ho : old = V * (G - E) * A) (hi : ideal = V * (W * D * U) * A) :
    U * (A * (old - ideal) * V) * W = P ∧
    (old - ideal).rank = P.rank := by
  have hwu : W * U = 1 := mul_eq_one_comm.mp huw
  have restore (Z : Matrix Y Y ℂ) : A * (V * Z * A) * V = Z := by
    rw [← Matrix.mul_assoc A, ← Matrix.mul_assoc A, hav, Matrix.one_mul,
      Matrix.mul_assoc, hav, Matrix.mul_one]
  have back : U * (A * (old - ideal) * V) * W = P := by
    rw [ho, hi, ← Matrix.sub_mul, ← Matrix.mul_sub, restore, Matrix.mul_sub,
      Matrix.sub_mul, he, ← Matrix.mul_assoc U (W * D) U, ← Matrix.mul_assoc U W, huw, Matrix.one_mul,
      Matrix.mul_assoc D U W, huw, Matrix.mul_one, add_comm, add_sub_cancel_right]
  have forward : old - ideal = V * (W * P * U) * A := by
    have hg : G - E = W * (D + P) * U := by
      rw [← he, ← Matrix.mul_assoc W, ← Matrix.mul_assoc W, hwu, Matrix.one_mul,
        Matrix.mul_assoc, hwu, Matrix.mul_one]
    rw [ho, hi, hg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
      add_comm, add_sub_cancel_right]
  refine ⟨back, le_antisymm ?_ ?_⟩
  · rw [forward]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
      ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)))
  · rw [← back]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
      ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)))

end Q484.Tensor
