import GeoN29EventGrow
import GeoN29ShortEventRead

namespace Q484.Height.GeoN29
open Filter

theorem shortEventGrow : ∀ {k L V H S O : Type} [Field k] [Field L] [Algebra k L]
    [AddCommGroup V] [Module k V] [AddCommGroup H] [Module L H]
    (v : (k × k) ≃ₗ[k] V) (c : k)
    (w : Module.Basis (Fin 2) L H) (e : TensorProduct k L V ≃ₗ[L] H)
    (s : S) (a : S → L) (C : S → Matrix (Fin 2) (Fin 2) L)
    (sign : a s = -(algebraMap k L c))
    (long : (LinearMap.toMatrix (((Module.Basis.finTwoProd k).map v).baseChange L)
      w e.toLinearMap).transpose = C s),
    ∃ b : Module.Basis (Fin 2) k V, b 0 = v (1, 0) ∧ b 1 = v (-c, 1) ∧
      (LinearMap.toMatrix (b.baseChange L) w e.toLinearMap).transpose =
        (!![1,0;a s,1] : Matrix (Fin 2) (Fin 2) L) * C s ∧
      ∀ (T : O → Module.End k V) (lift : O)
        (J : ℕ → Type) (A : ∀ m, J m → Matrix (Fin 2) (Fin 2) L)
        (B : S → Matrix (Fin 2) (Fin 2) L) (X Y U : Matrix (Fin 2) (Fin 2) L),
        X = (!![(v.symm (T lift (v (1,0)))).1, (v.symm (T lift (v (1,0)))).2;
                 (v.symm (T lift (v (0,1)))).1, (v.symm (T lift (v (0,1)))).2] :
                 Matrix (Fin 2) (Fin 2) k).map (algebraMap k L) →
        (∀ᶠ m : ℕ in Filter.atTop, ∀ j : J m, A m j * X = Y * A m j) →
        (∀ᶠ m : ℕ in Filter.atTop, ∀ j : J m, A m j = U ^ m * B s) →
        ∀ (n : ℕ) (j₀ : J n), IsUnit U → IsUnit (A n j₀) →
        (∀ m (j : J m), ∃ l : J (m+1), A (m+1) l = U * A m j) →
        Commute Y U ∧ ∀ N : ℕ, ∃ m ≥ N, ∃ j : J m, ∃ l : J (m + 1),
          IsUnit (A m j) ∧ A (m + 1) l = U * A m j ∧
          A m j * X = Y * A m j ∧ A m j = U ^ m * B s ∧
          A m j * (!![1,0;-(a s),1] : Matrix (Fin 2) (Fin 2) L) *
            (LinearMap.toMatrix b b (T lift)).transpose.map (algebraMap k L) =
          Y * (A m j * (!![1,0;-(a s),1] : Matrix (Fin 2) (Fin 2) L)) ∧
          A m j * (!![1,0;-(a s),1] : Matrix (Fin 2) (Fin 2) L) =
            U ^ m * (B s * (!![1,0;-(a s),1] : Matrix (Fin 2) (Fin 2) L)) := by
  intro k L V H S O _ _ _ _ _ _ _ v c w e s a C sign long
  obtain ⟨b, zero, one, forward, consume⟩ :=
    shortEventRead (O := O) v c w e s a C sign long
  refine ⟨b, zero, one, forward, ?_⟩
  intro T lift J A B X Y U hx square reading n j₀ unitU seed step
  apply consume T lift J A B X Y U hx
  exact eventGrow J A s a B (fun _ => 1) X Y U
    (by simpa only [mul_one] using square)
    (by simpa only [mul_one] using reading)
    n j₀ unitU isUnit_one seed step

end Q484.Height.GeoN29
