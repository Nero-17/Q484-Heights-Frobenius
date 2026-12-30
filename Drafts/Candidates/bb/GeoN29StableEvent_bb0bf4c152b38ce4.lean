import GeoN29StablePower

namespace Q484.Height.GeoN29

theorem stableEvent {k L V H E D S : Type} [Field k] [Field L] [Algebra k L]
    [AddCommGroup V] [Module k V] [AddCommGroup H] [Module L H]
    [Field E] [Algebra ℚ E] [DivisionRing D] [Algebra ℚ D]
    (ι : E →ₐ[ℚ] D) (P : Dᵐᵒᵖ →+* Module.End L H)
    (e : TensorProduct k L V ≃ₗ[L] H) (α : E) (T₀ : Module.End k V)
    (b : Module.Basis (Fin 2) k V) (w : Module.Basis (Fin 2) L H)
    (f : Module.End L H) (F : ℕ → H ≃ₗ[L] H)
    (power : ∀ m, (F m).toLinearMap = f ^ m)
    (J : ℕ → Type) (A : ∀ m, J m → Matrix (Fin 2) (Fin 2) L)
    (s : S) (a : S → L) (C B : S → Matrix (Fin 2) (Fin 2) L)
    (G : L → Matrix (Fin 2) (Fin 2) L)
    (X Y U : Matrix (Fin 2) (Fin 2) L)
    (hx : X = (LinearMap.toMatrix (b.baseChange L) (b.baseChange L) (T₀.baseChange L)).transpose)
    (hy : Y = (LinearMap.toMatrix w w (P (MulOpposite.op (ι α)))).transpose)
    (hu : U = (LinearMap.toMatrix w w f).transpose)
    (inverseReadAt :
      (LinearMap.toMatrix (b.baseChange L) w e.toLinearMap).transpose = G (a s) * C s →
      C s * B s = 1 → G (a s) * G (-(a s)) = 1 →
      (LinearMap.toMatrix w (b.baseChange L) e.symm.toLinearMap).transpose = B s * G (-(a s)))
    (forward : (LinearMap.toMatrix (b.baseChange L) w e.toLinearMap).transpose =
      G (a s) * C s)
    (pair : C s * B s = 1) (gauge : G (a s) * G (-(a s)) = 1)
    (read : ∀ m (j : J m), A m j * G (-(a s)) * X = Y * (A m j * G (-(a s))) →
      A m j * G (-(a s)) = U ^ m * (B s * G (-(a s))))
    (event : Commute Y U ∧ ∃ m, ∃ j : J m,
      A m j * G (-(a s)) * X = Y * (A m j * G (-(a s)))) :
    ∀ x, e (T₀.baseChange L x) = P (MulOpposite.op (ι α)) (e x) := by
  obtain ⟨comm, m, j, square⟩ := event
  refine stablePower ι P e α T₀ b w f F power
    (fun n => {i : J n // A n i * G (-(a s)) * X = Y * (A n i * G (-(a s)))})
    (fun n i => A n i.val) (G (-(a s))) X Y U hx hy hu ?_
    ⟨comm, m, ⟨j, square⟩, square⟩
  intro n i
  rw [inverseReadAt forward pair gauge]
  exact read n i.val i.property

end Q484.Height.GeoN29
