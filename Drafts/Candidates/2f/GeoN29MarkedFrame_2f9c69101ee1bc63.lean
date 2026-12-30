import GeoN29MarkedReduction
import GeoN29GeometricFrame

namespace Q484.Height.GeoN29

theorem markedFrame {k L V H E D S R M O X Y Z : Type}
    [Field k] [Field L] [Algebra k L]
    [AddCommGroup V] [Module k V] [AddCommGroup H] [Module L H]
    [Field E] [Algebra ℚ E] [DivisionRing D] [Algebra ℚ D] [Ring R] [Ring O]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (sp : O →+* R) (inj : Function.Injective sp)
    (generic : O →+* AddMonoid.End X) (act : R →+* AddMonoid.End Z)
    (faithful : Function.Injective act) (inclD : R →+* D) (ι : E →ₐ[ℚ] D)
    (π₀ lift : O) (β : R) (α : E) (red : sp lift = β) (chosen : inclD β = ι α)
    (r : X →+ Y) (f : Y ≃+ Z) (surj : Function.Surjective r)
    (natural : ∀ (d : O) (x : X), f (r (generic d x)) = act (sp d) (f (r x)))
    (powers : ∀ (m : ℕ) (x : X), f (r ((generic π₀ ^ m) x)) = (act β ^ m) (f (r x)))
    (ns : ∀ z : ℤ, act β ≠ (z : AddMonoid.End Z))
    (T : O → Module.End k V) (P : Dᵐᵒᵖ →+* Module.End L H)
    (e : TensorProduct k L V ≃ₗ[L] H)
    (b : Module.Basis (Fin 2) k V) (w : Module.Basis (Fin 2) L H)
    (ρ : D → Matrix (Fin 2) (Fin 2) L)
    (rows : ∀ d, ρ d = (LinearMap.toMatrix w w (P (MulOpposite.op d))).transpose)
    (pull : M → Module.End L H) (c₀ cF : M) (sF : R)
    (actual₀ : pull c₀ = P (MulOpposite.op (inclD β)))
    (actualF : pull cF = P (MulOpposite.op (inclD sF)))
    (J : ℕ → Type) (A : ∀ m, J m → Matrix (Fin 2) (Fin 2) L)
    (s : S) (a : S → L) (C B : S → Matrix (Fin 2) (Fin 2) L)
    (U W : Matrix (Fin 2) (Fin 2) L)
    (realize : U = ρ (inclD sF))
    (forward : (LinearMap.toMatrix (b.baseChange L) w e.toLinearMap).transpose =
      (!![1,0;a s,1] : Matrix (Fin 2) (Fin 2) L) * C s)
    (pair : C s * B s = 1) (right : U * W = 1)
    (n : ℕ) (l : J n) (ha : W ^ n * A n l = B s)
    (stable : ∀ m (j : J m), W ^ m * A m j = W ^ n * A n l)
    (event : Commute (ρ (inclD β)) U ∧ ∃ m, ∃ j : J m,
      A m j * (!![1,0;-(a s),1] : Matrix (Fin 2) (Fin 2) L) *
        (LinearMap.toMatrix b b (T lift)).transpose.map (algebraMap k L) =
      ρ (inclD β) * (A m j * (!![1,0;-(a s),1] : Matrix (Fin 2) (Fin 2) L))) :
    sp π₀ = β ∧ π₀ = lift ∧ (∀ z : ℤ, π₀ ≠ (z : O)) ∧
      ∀ x, e ((T π₀).baseChange L x) = P (MulOpposite.op (ι α)) (e x) := by
  obtain ⟨same, eq, reduce, nonscalar⟩ :=
    markedReduction sp inj generic act faithful inclD ι π₀ lift β α red chosen r f surj natural powers ns
  refine ⟨same, eq, nonscalar, ?_⟩
  have read₀ : ρ (inclD β) = (LinearMap.toMatrix w w (pull c₀)).transpose := by
    rw [actual₀, rows]
  have actual : pull c₀ = P (MulOpposite.op (inclD (sp π₀))) := by
    rw [same, actual₀]
  refine geometricFrame ι P e α (T π₀) b w inclD ρ rows pull c₀ cF (sp π₀) sF
    reduce actual actualF J A s a C B (ρ (inclD β)) U W read₀ realize forward pair right
    n l ha stable ?_
  rw [eq]
  exact event

end Q484.Height.GeoN29
