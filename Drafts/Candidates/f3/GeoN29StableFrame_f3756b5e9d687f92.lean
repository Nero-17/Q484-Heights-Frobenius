import GeoN29StableCancel
import GeoN29BaseChangeRows
import GeoN29StableGaugeEvent

namespace Q484.Height.GeoN29

theorem stableFrame {k L V H E D S : Type} [Field k] [Field L] [Algebra k L]
    [AddCommGroup V] [Module k V] [AddCommGroup H] [Module L H]
    [Field E] [Algebra ℚ E] [DivisionRing D] [Algebra ℚ D]
    (ι : E →ₐ[ℚ] D) (P : Dᵐᵒᵖ →+* Module.End L H)
    (e : TensorProduct k L V ≃ₗ[L] H) (α : E) (T₀ : Module.End k V)
    (b : Module.Basis (Fin 2) k V) (w : Module.Basis (Fin 2) L H)
    (f : Module.End L H) (g : H ≃ₗ[L] H) (hg : g.toLinearMap = f)
    (J : ℕ → Type) (A : ∀ m, J m → Matrix (Fin 2) (Fin 2) L)
    (s : S) (a : S → L) (C B : S → Matrix (Fin 2) (Fin 2) L)
    (Y U W : Matrix (Fin 2) (Fin 2) L)
    (hy : Y = (LinearMap.toMatrix w w (P (MulOpposite.op (ι α)))).transpose)
    (hu : U = (LinearMap.toMatrix w w f).transpose)
    (forward : (LinearMap.toMatrix (b.baseChange L) w e.toLinearMap).transpose =
      (!![1,0;a s,1] : Matrix (Fin 2) (Fin 2) L) * C s)
    (pair : C s * B s = 1) (right : U * W = 1)
    (n : ℕ) (l : J n) (ha : W ^ n * A n l = B s)
    (stable : ∀ m (j : J m), W ^ m * A m j = W ^ n * A n l)
    (event : Commute Y U ∧ ∃ m, ∃ j : J m,
      A m j * (!![1,0;-(a s),1] : Matrix (Fin 2) (Fin 2) L) *
        (LinearMap.toMatrix b b T₀).transpose.map (algebraMap k L) =
      Y * (A m j * (!![1,0;-(a s),1] : Matrix (Fin 2) (Fin 2) L))) :
    ∀ x, e (T₀.baseChange L x) = P (MulOpposite.op (ι α)) (e x) := by
  refine stableGaugeEvent ι P e α T₀ b w f (fun m => g ^ m) ?_ J A s a C B
    ((LinearMap.toMatrix b b T₀).transpose.map (algebraMap k L)) Y U
    (baseChangeRows (L := L) b T₀) hy hu forward pair ?_ event
  · intro m
    rw [stableEquivPower g m, hg]
  · intro m j _
    exact stableCancel J A U W (B s) _ right n l ha stable m j

end Q484.Height.GeoN29
