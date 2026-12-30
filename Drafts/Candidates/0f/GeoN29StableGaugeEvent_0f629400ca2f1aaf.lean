import GeoN29StableEvent
import GeoN29InverseRead

namespace Q484.Height.GeoN29

theorem stableGaugeEvent {k L V H E D S : Type} [Field k] [Field L] [Algebra k L]
    [AddCommGroup V] [Module k V] [AddCommGroup H] [Module L H]
    [Field E] [Algebra ℚ E] [DivisionRing D] [Algebra ℚ D]
    (ι : E →ₐ[ℚ] D) (P : Dᵐᵒᵖ →+* Module.End L H)
    (e : TensorProduct k L V ≃ₗ[L] H) (α : E) (T₀ : Module.End k V)
    (b : Module.Basis (Fin 2) k V) (w : Module.Basis (Fin 2) L H)
    (f : Module.End L H) (F : ℕ → H ≃ₗ[L] H)
    (power : ∀ m, (F m).toLinearMap = f ^ m)
    (J : ℕ → Type) (A : ∀ m, J m → Matrix (Fin 2) (Fin 2) L)
    (s : S) (a : S → L) (C B : S → Matrix (Fin 2) (Fin 2) L)
    (X Y U : Matrix (Fin 2) (Fin 2) L)
    (hx : X = (LinearMap.toMatrix (b.baseChange L) (b.baseChange L) (T₀.baseChange L)).transpose)
    (hy : Y = (LinearMap.toMatrix w w (P (MulOpposite.op (ι α)))).transpose)
    (hu : U = (LinearMap.toMatrix w w f).transpose)
    (forward : (LinearMap.toMatrix (b.baseChange L) w e.toLinearMap).transpose =
      (!![1,0;a s,1] : Matrix (Fin 2) (Fin 2) L) * C s)
    (pair : C s * B s = 1)
    (read : ∀ m (j : J m), A m j * (!![1,0;-(a s),1] : Matrix (Fin 2) (Fin 2) L) * X = Y * (A m j * (!![1,0;-(a s),1] : Matrix (Fin 2) (Fin 2) L)) →
      A m j * (!![1,0;-(a s),1] : Matrix (Fin 2) (Fin 2) L) = U ^ m * (B s * (!![1,0;-(a s),1] : Matrix (Fin 2) (Fin 2) L)))
    (event : Commute Y U ∧ ∃ m, ∃ j : J m,
      A m j * (!![1,0;-(a s),1] : Matrix (Fin 2) (Fin 2) L) * X = Y * (A m j * (!![1,0;-(a s),1] : Matrix (Fin 2) (Fin 2) L))) :
    ∀ x, e (T₀.baseChange L x) = P (MulOpposite.op (ι α)) (e x) := by
  let G : L → Matrix (Fin 2) (Fin 2) L := fun c => !![1,0;c,1]
  have gauge : G (a s) * G (-(a s)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  exact stableEvent ι P e α T₀ b w f F power J A s a C B G X Y U hx hy hu
    (inverseRead e b w s a C B G) forward pair gauge read event

end Q484.Height.GeoN29
