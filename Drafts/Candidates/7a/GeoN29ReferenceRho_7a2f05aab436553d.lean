import GeoN29MarkedScalarRows

namespace Q484.Height.GeoN29

theorem referenceRho : ∀ {R L V H D A M : Type} [CommRing R] [Field L] [Algebra R L]
    [AddCommGroup V] [Module R V] [AddCommGroup H] [Module L H]
    [Ring D] [DivisionRing A]
    (I : Ideal R) [IsHausdorff I R]
    (w₀ : Module.Basis (Fin 2) R V) (β : D) (T : D → Module.End R V)
    (Y₀ : Matrix (Fin 2) (Fin 2) R)
    (Z : ∀ n : ℕ, Matrix (Fin 2) (Fin 2) (R ⧸ I^(n+1)))
    (reference : ∀ n : ℕ, Y₀.map (Ideal.Quotient.mk (I^(n+1))) = Z n)
    (reduced : ∀ n : ℕ, (LinearMap.toMatrix w₀ w₀ (T β)).transpose.map
      (Ideal.Quotient.mk (I^(n+1))) = Z n)
    (e : TensorProduct R L V ≃ₗ[L] H) (w : Module.Basis (Fin 2) L H)
    (frame : w = (w₀.baseChange L).map e)
    (inclD : D →+* A) (P : Aᵐᵒᵖ →+* Module.End L H)
    (ρ : A → Matrix (Fin 2) (Fin 2) L)
    (rows : ∀ d, ρ d = (LinearMap.toMatrix w w (P (MulOpposite.op d))).transpose)
    (pull : M → Module.End L H) (c₀ : M)
    (actual₀ : pull c₀ = P (MulOpposite.op (inclD β)))
    (compatible : ∀ i : Fin 2, pull c₀ (e (TensorProduct.tmul R (1 : L) (w₀ i))) =
      e (TensorProduct.tmul R (1 : L) (T β (w₀ i)))),
    Y₀ = (LinearMap.toMatrix w₀ w₀ (T β)).transpose ∧
    Y₀.map (algebraMap R L) = ρ (inclD β) := by
  intro R L V H D A M _ _ _ _ _ _ _ _ _ I _ w₀ β T Y₀ Z reference reduced e w frame inclD P ρ rows pull c₀ actual₀ compatible
  have same : Y₀ = (LinearMap.toMatrix w₀ w₀ (T β)).transpose := by
    funext i
    apply IsHausdorff.StrictMono.funext' I (a := Nat.succ) (fun _ _ h => Nat.succ_lt_succ h)
    intro n j
    exact congrFun (congrFun ((reference n).trans (reduced n).symm) i) j
  refine ⟨same, ?_⟩
  rw [same]
  exact markedScalarRows w₀ β T e w frame inclD P ρ rows pull c₀ actual₀ compatible

end Q484.Height.GeoN29
