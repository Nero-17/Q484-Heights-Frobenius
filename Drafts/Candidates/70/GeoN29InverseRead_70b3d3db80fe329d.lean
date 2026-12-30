import Mathlib

namespace Q484.Height.GeoN29

theorem inverseRead {k L V H S : Type} [Field k] [Field L] [Algebra k L]
    [AddCommGroup V] [Module k V] [AddCommGroup H] [Module L H]
    (e : TensorProduct k L V ≃ₗ[L] H)
    (b : Module.Basis (Fin 2) k V) (w : Module.Basis (Fin 2) L H)
    (s : S) (a : S → L) (P B : S → Matrix (Fin 2) (Fin 2) L)
    (G : L → Matrix (Fin 2) (Fin 2) L)
    (forward : (LinearMap.toMatrix (b.baseChange L) w e.toLinearMap).transpose =
      G (a s) * P s)
    (pair : P s * B s = 1) (gauge : G (a s) * G (-(a s)) = 1) :
    (LinearMap.toMatrix w (b.baseChange L) e.symm.toLinearMap).transpose =
      B s * G (-(a s)) := by
  have left : (LinearMap.toMatrix w (b.baseChange L) e.symm.toLinearMap).transpose *
      (LinearMap.toMatrix (b.baseChange L) w e.toLinearMap).transpose = 1 := by
    have comp : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
      ext z
      simp
    rw [← Matrix.transpose_mul, ← LinearMap.toMatrix_comp w (b.baseChange L) w, comp]
    simp
  have right : (LinearMap.toMatrix (b.baseChange L) w e.toLinearMap).transpose *
      (B s * G (-(a s))) = 1 := by
    rw [forward, mul_assoc, ← mul_assoc (P s), pair, one_mul, gauge]
  exact left_inv_eq_right_inv left right

end Q484.Height.GeoN29
