import GeoN29FrobFrame
import GeoN29StableFrame
import GeoN29StableCancel

namespace Q484.Height.GeoN29

theorem geometricFrame {k L V H E D S R M : Type} [Field k] [Field L] [Algebra k L]
    [AddCommGroup V] [Module k V] [AddCommGroup H] [Module L H]
    [Field E] [Algebra ℚ E] [DivisionRing D] [Algebra ℚ D] [Ring R]
    (ι : E →ₐ[ℚ] D) (P : Dᵐᵒᵖ →+* Module.End L H)
    (e : TensorProduct k L V ≃ₗ[L] H) (α : E) (T₀ : Module.End k V)
    (b : Module.Basis (Fin 2) k V) (w : Module.Basis (Fin 2) L H)
    (inclD : R →+* D) (ρ : D → Matrix (Fin 2) (Fin 2) L)
    (rows : ∀ d, ρ d = (LinearMap.toMatrix w w (P (MulOpposite.op d))).transpose)
    (pull : M → Module.End L H) (c₀ cF : M) (s₀ sF : R)
    (reduce : inclD s₀ = ι α)
    (actual₀ : pull c₀ = P (MulOpposite.op (inclD s₀)))
    (actualF : pull cF = P (MulOpposite.op (inclD sF)))
    (J : ℕ → Type) (A : ∀ m, J m → Matrix (Fin 2) (Fin 2) L)
    (s : S) (a : S → L) (C B : S → Matrix (Fin 2) (Fin 2) L)
    (Y U W : Matrix (Fin 2) (Fin 2) L)
    (read₀ : Y = (LinearMap.toMatrix w w (pull c₀)).transpose)
    (realize : U = ρ (inclD sF))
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
  have nonzero : inclD sF ≠ 0 := by
    intro h
    have zero : U = 0 := by
      rw [realize, h, rows]
      simp
    rw [zero, zero_mul] at right
    exact zero_ne_one right
  obtain ⟨g, hg, _, hu, _⟩ :=
    frobFrame w P inclD ρ rows pull cF sF (ι α) nonzero actualF U realize stableEquivPower
  have hy : Y = (LinearMap.toMatrix w w (P (MulOpposite.op (ι α)))).transpose := by
    rw [read₀, actual₀, reduce]
  exact stableFrame ι P e α T₀ b w (pull cF) g hg J A s a C B Y U W hy hu
    forward pair right n l ha stable event

end Q484.Height.GeoN29
