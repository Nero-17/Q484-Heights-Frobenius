import Mathlib

namespace Q484.Height.GeoN29

theorem levelFrame {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (I : Ideal R) (v : (R × R) ≃ₗ[R] V)
    (w₀ : Module.Basis (Fin 2) R V) (origin : w₀ = (Module.Basis.finTwoProd R).map v)
    (H : ℕ → Type) [∀ n, AddCommGroup (H n)] [∀ n, Module (R ⧸ I^(n+1)) (H n)]
    (e : ∀ n, TensorProduct R (R ⧸ I^(n+1)) V ≃ₗ[R ⧸ I^(n+1)] H n)
    (a : ∀ n, ((R ⧸ I^(n+1)) × (R ⧸ I^(n+1))) ≃ₗ[R ⧸ I^(n+1)] H n)
    (reduce : ∀ n, V → H n)
    (pure : ∀ n z, e n (TensorProduct.tmul R 1 z) = reduce n z)
    (scalar : ∀ n x, reduce n (v x) =
      a n (algebraMap R (R ⧸ I^(n+1)) x.1, algebraMap R (R ⧸ I^(n+1)) x.2)) :
    ∀ n, (w₀.baseChange (R ⧸ I^(n+1))).map (e n) =
      (Module.Basis.finTwoProd (R ⧸ I^(n+1))).map (a n) := by
  intro n
  apply Module.Basis.eq_of_apply_eq
  intro i
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, pure, origin,
    Module.Basis.map_apply, scalar, Module.Basis.map_apply]
  fin_cases i <;> simp

end Q484.Height.GeoN29
