import Mathlib

namespace Q484.Height.GeoN29

theorem rowConjugate : ∀ {K H : Type} [Field K] [AddCommGroup H] [Module K H]
    (d w : Module.Basis (Fin 2) K H) (Y : Matrix (Fin 2) (Fin 2) K)
    (values : Fin 2 → K)
    (rows : ∀ i, Matrix.vecMul (w.repr (d i)) Y = values i • w.equivFun (d i)),
    (w.toMatrix d).transpose * Y = Matrix.diagonal values * (w.toMatrix d).transpose ∧
    (w.toMatrix d).transpose * Y * (d.toMatrix w).transpose = Matrix.diagonal values ∧
    Y = (d.toMatrix w).transpose * Matrix.diagonal values * (w.toMatrix d).transpose := by
  intro K H _ _ _ d w Y values rows
  have left : (d.toMatrix w).transpose * (w.toMatrix d).transpose = 1 := by
    rw [← Matrix.transpose_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]
  have right : (w.toMatrix d).transpose * (d.toMatrix w).transpose = 1 := by
    rw [← Matrix.transpose_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]
  have intertwine : (w.toMatrix d).transpose * Y =
      Matrix.diagonal values * (w.toMatrix d).transpose := by
    ext i j
    rw [Matrix.diagonal_mul]
    exact congrFun (rows i) j
  refine ⟨intertwine, ?_, ?_⟩
  · rw [intertwine, Matrix.mul_assoc, right, mul_one]
  · rw [Matrix.mul_assoc, ← intertwine, ← Matrix.mul_assoc, left, one_mul]

end Q484.Height.GeoN29
