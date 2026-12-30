import GeoN32OriginalBound

namespace Q484.Height.GeoN29

theorem originalAll {K D H : Type} [Field K] [Algebra ℚ K] [Ring D] [Algebra ℚ D]
    [AddCommGroup H] [Module K H]
    (k : Type) [Field k] [Algebra k K]
    (P : Dᵐᵒᵖ →+* Module.End K H) (b : Module.Basis (Fin 2) K H)
    (A : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) K)
    (rows : ∀ d : D, A d = (LinearMap.toMatrix b b (P (MulOpposite.op d))).transpose)
    (j : D)
    (entries : ∀ (d : D) (i t : Fin 2), A d i t ∈
      IntermediateField.adjoin k {LinearMap.toMatrix b b (P (MulOpposite.op j)) 1 0})
    (bound : Algebra.trdeg k
      (IntermediateField.adjoin k {LinearMap.toMatrix b b (P (MulOpposite.op j)) 1 0}) ≤ 1) :
    Algebra.trdeg k (IntermediateField.adjoin k
      (Set.range fun r : D × Fin 2 × Fin 2 =>
        LinearMap.toMatrix b b (P (MulOpposite.op r.1)) r.2.1 r.2.2)) ≤ 1 := by
  have one : (1 : Matrix (Fin 2) (Fin 2) k).map (algebraMap k K) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  refine Q484.JointCrystal.geoN32OriginalBound
    (IntermediateField.adjoin k {LinearMap.toMatrix b b (P (MulOpposite.op j)) 1 0})
    1 1 (fun d : D => LinearMap.toMatrix b b (P (MulOpposite.op d)))
    (by rw [one, Matrix.one_mul]) ?_ bound
  intro d i t
  rw [one, Matrix.one_mul, Matrix.mul_one]
  have h := entries d t i
  rw [rows d, Matrix.transpose_apply] at h
  exact h

end Q484.Height.GeoN29
