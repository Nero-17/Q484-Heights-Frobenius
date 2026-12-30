import Mathlib

namespace Q484.Height.GeoN29

theorem levelNatural {R V D C : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (I : Ideal R) (w₀ : Module.Basis (Fin 2) R V) (β : D) (T : D → Module.End R V)
    (H K : ℕ → Type) [∀ n, AddCommGroup (H n)] [∀ n, Module (R ⧸ I^(n+1)) (H n)]
    [∀ n, AddCommGroup (K n)] [∀ n, Module (R ⧸ I^(n+1)) (K n)]
    (e : ∀ n, TensorProduct R (R ⧸ I^(n+1)) V ≃ₗ[R ⧸ I^(n+1)] H n)
    (refineMap : ∀ n, H n ≃ₗ[R ⧸ I^(n+1)] K n)
    (pull : ∀ n, D → Module.End (R ⧸ I^(n+1)) (H n))
    (cls : C → V) (surj : Function.Surjective cls)
    (image : D → C → C) (induced : ∀ z, cls (image β z) = T β (cls z))
    (finite : ∀ n, C → H n) (refined : ∀ n, C → K n)
    (reduce : ∀ n z, finite n z = e n (TensorProduct.tmul R 1 (cls z)))
    (restrict : ∀ n z, refined n z = refineMap n (finite n z))
    (cover : ∀ n z, refineMap n (pull n β (finite n z)) = refined n (image β z)) :
    ∀ n i, pull n β (e n (TensorProduct.tmul R 1 (w₀ i))) =
      e n (TensorProduct.tmul R 1 (T β (w₀ i))) := by
  intro n i
  obtain ⟨z, hz⟩ := surj (w₀ i)
  apply (refineMap n).injective
  rw [← hz, ← reduce n z, cover, restrict, reduce n (image β z), induced]

end Q484.Height.GeoN29
