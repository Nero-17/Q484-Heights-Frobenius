import Mathlib

namespace Q484.Height.GeoN29

theorem quotientModel : ∀ {O B R : Type} [CommRing O] [CommRing B] [CommRing R]
    (I : Ideal R) (β : O →+* R) (α : B →+* R)
    (A : WeierstrassCurve.Affine O) (A₀ : WeierstrassCurve.Affine B)
    (W : WeierstrassCurve.Affine R) (hw : W = A.map β)
    (D : Matrix (Fin 2) (Fin 2) B)
    (Z : ∀ n : ℕ, Matrix (Fin 2) (Fin 2) (R ⧸ I^(n+1))) (n : ℕ),
    let π := Ideal.Quotient.mk (I^(n+1))
    letI : Algebra O R := β.toAlgebra
    letI : Algebra B R := α.toAlgebra
    letI : Algebra O (R ⧸ I^(n+1)) := (π.comp β).toAlgebra
    letI : Algebra B (R ⧸ I^(n+1)) := (π.comp α).toAlgebra
    IsScalarTower O R (R ⧸ I^(n+1)) ∧ IsScalarTower B R (R ⧸ I^(n+1)) ∧
    ∀ Q : WeierstrassCurve.Affine (R ⧸ I^(n+1)) →
      WeierstrassCurve.Affine (R ⧸ I^(n+1)) →
      Matrix (Fin 2) (Fin 2) (R ⧸ I^(n+1)) →
      Matrix (Fin 2) (Fin 2) (R ⧸ I^(n+1)) → Prop,
      Q (A₀.map (algebraMap B (R ⧸ I^(n+1)))) (A.map (algebraMap O (R ⧸ I^(n+1))))
        (D.map (algebraMap B (R ⧸ I^(n+1)))) (Z n) ↔
      Q ((A₀.map α).map π) (W.map π) ((D.map α).map π) (Z n) := by
  intro O B R _ _ _ I β α A A₀ W hw D Z n π
  dsimp only
  refine ⟨IsScalarTower.of_algebraMap_eq (fun _ => rfl),
    IsScalarTower.of_algebraMap_eq (fun _ => rfl), ?_⟩
  intro Q
  rw [hw]
  unfold WeierstrassCurve.Affine.map
  rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map] <;> rfl

end Q484.Height.GeoN29
