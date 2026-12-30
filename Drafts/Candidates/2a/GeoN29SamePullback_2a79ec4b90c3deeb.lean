import GeoN35Opposite

namespace Q484.Height.GeoN29

theorem samePullback {K D H : Type} [Field K] [CharZero K]
    [DivisionRing D] [Algebra ℚ D] [AddCommGroup H] [Module K H]
    (b : Module.Basis (Fin 2) K H) (p : Dᵐᵒᵖ →+* Module.End K H)
    (A : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) K)
    (rows : ∀ d : D, A d = (LinearMap.toMatrix b b (p (MulOpposite.op d))).transpose) :
    ∃ R : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) K,
      (∀ d : D, R d = A d) ∧
      (∀ d : D, R d = (LinearMap.toMatrix b b (p (MulOpposite.op d))).transpose) ∧
      ∀ (d : D) (a : K),
        LinearMap.toMatrix b b (p (MulOpposite.op d)) = Matrix.diagonal ![a, -a] →
        A d = Matrix.diagonal ![a, -a] := by
  letI : Algebra ℚ (Module.End K H) :=
    Algebra.compHom (Module.End K H) (algebraMap ℚ K)
  have h : p.comp (algebraMap ℚ Dᵐᵒᵖ) = algebraMap ℚ (Module.End K H) :=
    Subsingleton.elim _ _
  let ρ : Dᵐᵒᵖ →ₐ[ℚ] Module.End K H :=
    { p with commutes' := fun q => DFunLike.congr_fun h q }
  obtain ⟨R, eq, diag⟩ := Q484.Height.GeoN35.pullbackMatrix b ρ
  have same : ∀ d : D, R d = A d := fun d => (eq d).trans (rows d).symm
  refine ⟨R, same, eq, ?_⟩
  intro d a hd
  exact (same d).symm.trans (diag d a hd)

end Q484.Height.GeoN29
