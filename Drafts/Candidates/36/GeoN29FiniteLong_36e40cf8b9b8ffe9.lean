import Mathlib

namespace Q484.Height.GeoN29
open Filter

theorem finiteLong {S R k L V O : Type} [CommRing S] [CommRing R]
    [Field k] [Field L] [Algebra k L] [AddCommGroup V] [Module k V]
    (I : Ideal R) [IsHausdorff I R] (δ : S →+* R) (f : R →+* L)
    (X₀ : Matrix (Fin 2) (Fin 2) S) (Y₀ : Matrix (Fin 2) (Fin 2) R)
    (Z : ∀ n : ℕ, Matrix (Fin 2) (Fin 2) (R ⧸ I ^ (n+1)))
    (v : (k × k) ≃ₗ[k] V) (T : O → Module.End k V) (lift : O)
    (J : ℕ → Type) (A : ∀ m, J m → Matrix (Fin 2) (Fin 2) R)
    (doubleBall : (X₀.map δ).map f =
      (!![(v.symm (T lift (v (1,0)))).1, (v.symm (T lift (v (1,0)))).2;
          (v.symm (T lift (v (0,1)))).1, (v.symm (T lift (v (0,1)))).2] :
          Matrix (Fin 2) (Fin 2) k).map (algebraMap k L))
    (reduction : ∀ n : ℕ, Y₀.map (Ideal.Quotient.mk (I ^ (n+1))) = Z n)
    (finite : ∀ᶠ m : ℕ in Filter.atTop, ∀ (j : J m) (n : ℕ),
      let π := Ideal.Quotient.mk (I ^ (n+1))
      (A m j).map π * X₀.map (π.comp δ) = Z n * (A m j).map π) :
    (X₀.map δ).map f =
      (!![(v.symm (T lift (v (1,0)))).1, (v.symm (T lift (v (1,0)))).2;
          (v.symm (T lift (v (0,1)))).1, (v.symm (T lift (v (0,1)))).2] :
          Matrix (Fin 2) (Fin 2) k).map (algebraMap k L) ∧
    ∀ᶠ m : ℕ in Filter.atTop, ∀ j : J m,
      (A m j).map f * (X₀.map δ).map f = Y₀.map f * (A m j).map f := by
  refine ⟨doubleBall, ?_⟩
  filter_upwards [finite] with m hm
  intro j
  have square : A m j * X₀.map δ = Y₀ * A m j := by
    funext i
    apply IsHausdorff.StrictMono.funext' I (a := Nat.succ) (fun _ _ h => Nat.succ_lt_succ h)
    intro n l
    have step := hm j n
    dsimp only at step
    have eq : (A m j * X₀.map δ).map (Ideal.Quotient.mk (I ^ (n+1))) =
        (Y₀ * A m j).map (Ideal.Quotient.mk (I ^ (n+1))) := by
      rw [Matrix.map_mul, Matrix.map_mul, reduction]
      exact step
    exact congrFun (congrFun eq i) l
  rw [← Matrix.map_mul, ← Matrix.map_mul, square]

end Q484.Height.GeoN29
