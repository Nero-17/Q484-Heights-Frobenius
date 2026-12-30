import Mathlib

namespace Q484.Height.GeoN29
open Filter

theorem quotientSquare : ∀ {O B R : Type} [CommRing O] [CommRing B] [CommRing R]
    (I : Ideal R) (β : O →+* R) (α : B →+* R)
    (A : WeierstrassCurve.Affine O) (A₀ : WeierstrassCurve.Affine B)
    (W : WeierstrassCurve.Affine R)
    (D : Matrix (Fin 2) (Fin 2) B)
    (Z : ∀ n : ℕ, Matrix (Fin 2) (Fin 2) (R ⧸ I^(n+1)))
    (J : ℕ → Type) (F : ∀ m, J m → Matrix (Fin 2) (Fin 2) R)
    (Diagram : ∀ n : ℕ, WeierstrassCurve.Affine (R ⧸ I^(n+1)) →
      WeierstrassCurve.Affine (R ⧸ I^(n+1)) →
      Matrix (Fin 2) (Fin 2) (R ⧸ I^(n+1)) →
      Matrix (Fin 2) (Fin 2) (R ⧸ I^(n+1)) →
      Matrix (Fin 2) (Fin 2) (R ⧸ I^(n+1)) → Prop)
    (transport : ∀ n : ℕ,
      let π := Ideal.Quotient.mk (I^(n+1))
      ∀ Q : WeierstrassCurve.Affine (R ⧸ I^(n+1)) →
        WeierstrassCurve.Affine (R ⧸ I^(n+1)) →
        Matrix (Fin 2) (Fin 2) (R ⧸ I^(n+1)) →
        Matrix (Fin 2) (Fin 2) (R ⧸ I^(n+1)) → Prop,
        Q (A₀.map (π.comp α)) (A.map (π.comp β)) (D.map (π.comp α)) (Z n) ↔
        Q ((A₀.map α).map π) (W.map π) ((D.map α).map π) (Z n))
    (square : ∀ n : ℕ,
      let π := Ideal.Quotient.mk (I^(n+1))
      ∀ M U V, Diagram n ((A₀.map α).map π) (W.map π) M U V → M * U = V * M)
    (finite : ∀ᶠ m : ℕ in atTop, ∀ (j : J m) (n : ℕ),
      let π := Ideal.Quotient.mk (I^(n+1))
      ∃ M, M = (F m j).map π ∧
        Diagram n (A₀.map (π.comp α)) (A.map (π.comp β)) M (D.map (π.comp α)) (Z n)),
    ∀ᶠ m : ℕ in atTop, ∀ (j : J m) (n : ℕ),
      let π := Ideal.Quotient.mk (I^(n+1))
      (F m j).map π * D.map (π.comp α) = Z n * (F m j).map π := by
  intro O B R _ _ _ I β α A A₀ W D Z J F Diagram transport square finite
  filter_upwards [finite] with m hm
  intro j n
  obtain ⟨M, eq, diagram⟩ := hm j n
  subst M
  have moved := (transport n (fun X Y U V =>
    Diagram n X Y ((F m j).map (Ideal.Quotient.mk (I^(n+1)))) U V)).mp diagram
  exact square n _ _ _ moved

end Q484.Height.GeoN29
