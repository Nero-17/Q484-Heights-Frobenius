import GeoN29CMProduct

namespace Q484.Height.GeoN29

theorem transposeRead {K D H : Type} [Field K] [CharZero K]
    [Ring D] [Algebra ℚ D] [AddCommGroup H] [Module K H]
    (k : Type) [Field k] [CharZero k] [Algebra k K]
    (b : Module.Basis (Fin 2) K H) (p : Dᵐᵒᵖ →+* Module.End K H)
    (A : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) K)
    (rows : ∀ d : D, A d = (LinearMap.toMatrix b b (p (MulOpposite.op d))).transpose)
    (j : D) (hz : A j 0 0 = 0) (q : ℚ) (hq : q ≠ 0)
    (square : A j * A j = algebraMap k K (q : k) • (1 : Matrix (Fin 2) (Fin 2) K)) :
    A j 1 0 = LinearMap.toMatrix b b (p (MulOpposite.op j)) 0 1 ∧
    IntermediateField.adjoin k {A j 0 1} =
      IntermediateField.adjoin k {LinearMap.toMatrix b b (p (MulOpposite.op j)) 0 1} ∧
    Algebra.trdeg k (IntermediateField.adjoin k
      {LinearMap.toMatrix b b (p (MulOpposite.op j)) 0 1}) ≤ 1 := by
  have entry : A j 1 0 = LinearMap.toMatrix b b (p (MulOpposite.op j)) 0 1 := by
    rw [rows j]
    rfl
  obtain ⟨_, left, right, bound⟩ :=
    Q484.Height.GeoN29CM.eitherEntry k (A j) hz q hq square
  have both := left.symm.trans right
  rw [right] at bound
  rw [entry] at both bound
  exact ⟨entry, both, bound⟩

end Q484.Height.GeoN29
