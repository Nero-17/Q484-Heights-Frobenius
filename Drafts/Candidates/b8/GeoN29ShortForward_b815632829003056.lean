import Mathlib

namespace Q484.Height.GeoN29

theorem shortForward {k L V H S : Type} [Field k] [Field L] [Algebra k L]
    [AddCommGroup V] [Module k V] [AddCommGroup H] [Module L H]
    (v : (k × k) ≃ₗ[k] V) (c : k) (b : Module.Basis (Fin 2) k V)
    (zero : b 0 = v (1, 0)) (one : b 1 = v (-c, 1))
    (w : Module.Basis (Fin 2) L H) (e : TensorProduct k L V ≃ₗ[L] H)
    (s : S) (a : S → L) (C : S → Matrix (Fin 2) (Fin 2) L)
    (sign : a s = -(algebraMap k L c))
    (long : (LinearMap.toMatrix (((Module.Basis.finTwoProd k).map v).baseChange L)
      w e.toLinearMap).transpose = C s) :
    (LinearMap.toMatrix (b.baseChange L) w e.toLinearMap).transpose =
      (!![1,0;a s,1] : Matrix (Fin 2) (Fin 2) L) * C s := by
  have decomp : ((-c, 1) : k × k) = (-c) • ((1, 0) : k × k) + (0, 1) := by
    ext <;> simp
  have scaled : TensorProduct.tmul k (1 : L) ((-c) • v (1, 0)) =
      a s • TensorProduct.tmul k (1 : L) (v (1, 0)) := by
    rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def,
      smul_eq_mul, map_neg, sign]
  rw [← long]
  ext i j
  fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, LinearMap.toMatrix_apply,
    zero, one, decomp, TensorProduct.tmul_add, scaled, -TensorProduct.tmul_smul]

end Q484.Height.GeoN29
