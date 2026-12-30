import Mathlib

namespace Q484.Height.GeoN34

theorem matrixAction {D L V : Type} [DivisionRing D] [Algebra ℚ D]
    [Field L] [Algebra ℚ L] [AddCommGroup V] [Module L V]
    [Algebra ℚ (Module.End L V)]
    (b : Module.Basis (Fin 2) L V) (ρ : D →ₐ[ℚ] Module.End L V) :
    ∃ R : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) L,
      (∀ d : D, R d = LinearMap.toMatrix b b (ρ d)) ∧
      ∀ (d : D) (a : L), LinearMap.toMatrix b b (ρ d) = Matrix.diagonal ![a, -a] →
        R d = Matrix.diagonal ![a, -a] := by
  let f : D →+* Matrix (Fin 2) (Fin 2) L :=
    (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toRingHom.comp ρ.toRingHom
  have e : f.comp (algebraMap ℚ D) = algebraMap ℚ (Matrix (Fin 2) (Fin 2) L) :=
    Subsingleton.elim _ _
  let R : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) L :=
    { f with commutes' := fun q => DFunLike.congr_fun e q }
  refine ⟨R, fun _ => rfl, ?_⟩
  intro d a hd
  exact hd

end Q484.Height.GeoN34
