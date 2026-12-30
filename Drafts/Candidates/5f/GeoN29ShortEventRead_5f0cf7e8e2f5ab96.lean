import GeoN29ShortDirect

namespace Q484.Height.GeoN29

theorem shortEventRead {k L V H S O : Type} [Field k] [Field L] [Algebra k L]
    [AddCommGroup V] [Module k V] [AddCommGroup H] [Module L H]
    (v : (k × k) ≃ₗ[k] V) (c : k)
    (w : Module.Basis (Fin 2) L H) (e : TensorProduct k L V ≃ₗ[L] H)
    (s : S) (a : S → L) (C : S → Matrix (Fin 2) (Fin 2) L)
    (sign : a s = -(algebraMap k L c))
    (long : (LinearMap.toMatrix (((Module.Basis.finTwoProd k).map v).baseChange L)
      w e.toLinearMap).transpose = C s) :
    ∃ b : Module.Basis (Fin 2) k V, b 0 = v (1, 0) ∧ b 1 = v (-c, 1) ∧
      (LinearMap.toMatrix (b.baseChange L) w e.toLinearMap).transpose =
        (!![1,0;a s,1] : Matrix (Fin 2) (Fin 2) L) * C s ∧
      ∀ (T : O → Module.End k V) (lift : O)
        (J : ℕ → Type) (A : ∀ m, J m → Matrix (Fin 2) (Fin 2) L)
        (B : S → Matrix (Fin 2) (Fin 2) L) (X Y U : Matrix (Fin 2) (Fin 2) L),
        X = (!![(v.symm (T lift (v (1,0)))).1, (v.symm (T lift (v (1,0)))).2;
                 (v.symm (T lift (v (0,1)))).1, (v.symm (T lift (v (0,1)))).2] :
                 Matrix (Fin 2) (Fin 2) k).map (algebraMap k L) →
        (Commute Y U ∧ ∀ N : ℕ, ∃ m ≥ N, ∃ j : J m, ∃ l : J (m + 1),
          IsUnit (A m j * 1) ∧ A (m + 1) l = U * A m j ∧
          A m j * 1 * X = Y * (A m j * 1) ∧ A m j * 1 = U ^ m * (B s * 1)) →
        Commute Y U ∧ ∀ N : ℕ, ∃ m ≥ N, ∃ j : J m, ∃ l : J (m + 1),
          IsUnit (A m j) ∧ A (m + 1) l = U * A m j ∧
          A m j * X = Y * A m j ∧ A m j = U ^ m * B s ∧
          A m j * (!![1,0;-(a s),1] : Matrix (Fin 2) (Fin 2) L) *
            (LinearMap.toMatrix b b (T lift)).transpose.map (algebraMap k L) =
          Y * (A m j * (!![1,0;-(a s),1] : Matrix (Fin 2) (Fin 2) L)) ∧
          A m j * (!![1,0;-(a s),1] : Matrix (Fin 2) (Fin 2) L) =
            U ^ m * (B s * (!![1,0;-(a s),1] : Matrix (Fin 2) (Fin 2) L)) := by
  obtain ⟨b, zero, one, forward, convertSquare⟩ :=
    shortDirect (O := O) v c w e s a C sign long
  refine ⟨b, zero, one, forward, ?_⟩
  rintro T lift J A B X Y U hx ⟨comm, grow⟩
  refine ⟨comm, ?_⟩
  intro N
  obtain ⟨m, hm, j, l, unit, step, square, reading⟩ := grow N
  simp only [mul_one] at unit square reading
  obtain ⟨_, _, _, same⟩ := convertSquare T lift (fun _ => Unit)
    (fun _ _ => A m j) X Y U hx comm ⟨m, (), square⟩
  refine ⟨m, hm, j, l, unit, step, square, reading, same, ?_⟩
  rw [reading, mul_assoc]

end Q484.Height.GeoN29
