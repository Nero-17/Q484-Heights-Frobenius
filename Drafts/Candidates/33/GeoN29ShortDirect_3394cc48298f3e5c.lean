import GeoN29ShortPair

namespace Q484.Height.GeoN29

theorem shortDirect {k L V H S O : Type} [Field k] [Field L] [Algebra k L]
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
        (X Y U : Matrix (Fin 2) (Fin 2) L),
        X = (!![(v.symm (T lift (v (1,0)))).1, (v.symm (T lift (v (1,0)))).2;
                 (v.symm (T lift (v (0,1)))).1, (v.symm (T lift (v (0,1)))).2] :
                 Matrix (Fin 2) (Fin 2) k).map (algebraMap k L) →
        Commute Y U → (∃ m, ∃ j : J m, A m j * X = Y * A m j) →
        Commute Y U ∧ ∃ m, ∃ j : J m,
          A m j * (!![1,0;-(a s),1] : Matrix (Fin 2) (Fin 2) L) *
            (LinearMap.toMatrix b b (T lift)).transpose.map (algebraMap k L) =
          Y * (A m j * (!![1,0;-(a s),1] : Matrix (Fin 2) (Fin 2) L)) := by
  obtain ⟨b, zero, one, forward, action⟩ := shortPair v c w e s a C sign long
  refine ⟨b, zero, one, forward, ?_⟩
  rintro T lift J A X Y U hx comm ⟨m, j, sq⟩
  refine ⟨comm, m, j, ?_⟩
  have shift : ∀ t : k, (!![1,0;t,1] : Matrix (Fin 2) (Fin 2) k).map (algebraMap k L) =
      !![1,0;algebraMap k L t,1] := by
    intro t
    ext i l
    fin_cases i <;> fin_cases l <;> simp
  have cancel : (!![1,0;-(a s),1] : Matrix (Fin 2) (Fin 2) L) *
      !![1,0;a s,1] = 1 := by
    ext i l
    fin_cases i <;> fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [action (T lift) _ rfl, Matrix.map_mul, Matrix.map_mul, shift, shift, map_neg,
    ← sign, ← hx]
  have pos : algebraMap k L c = -(a s) := by rw [sign, neg_neg]
  rw [pos, ← mul_assoc, ← mul_assoc, mul_assoc (A m j) _ (!![1,0;a s,1]),
    cancel, mul_one, sq, mul_assoc]

end Q484.Height.GeoN29
