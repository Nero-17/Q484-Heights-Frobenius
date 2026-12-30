import GeoN29SubfamilyJoint

namespace Q484.Height.GeoN29

theorem subfamilyFromGrowth : ∀ {E D H V O R S M X Y Z : Type} [Field E] [DivisionRing D]
    [Algebra ℚ E] [Algebra ℚ D] [Algebra.IsCentral ℚ D] [Ring O] [Ring R]
    (p : ℕ) [Fact p.Prime] [AddCommGroup H] [Module ℂ_[p] H]
    [AddCommGroup V] [Module (↥(algebraicClosure ℚ ℂ_[p])) V]
    (κ : AlgebraicClosure ℚ →+* ℂ_[p]) (χ : E →+* AlgebraicClosure ℚ)
    (dimE : Module.finrank ℚ E = 2) (dimD : Module.finrank ℚ D = 4)
    (ι : E →ₐ[ℚ] D) (σ : E ≃+* E) (nontriv : σ ≠ RingEquiv.refl E)
    (inv : Function.Involutive σ)
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (sp : O →+* R) (inj : Function.Injective sp)
    (generic : O →+* AddMonoid.End X) (act : R →+* AddMonoid.End Z)
    (faithful : Function.Injective act) (inclD : R →+* D)
    (π₀ lift : O) (β : R) (α : E) (red : sp lift = β) (chosen : inclD β = ι α)
    (r : X →+ Y) (f : Y ≃+ Z) (surj : Function.Surjective r)
    (natural : ∀ (d : O) (x : X), f (r (generic d x)) = act (sp d) (f (r x)))
    (powers : ∀ (m : ℕ) (x : X), f (r ((generic π₀ ^ m) x)) = (act β ^ m) (f (r x)))
    (ns : ∀ z : ℤ, act β ≠ (z : AddMonoid.End Z))
    (T : O → Module.End (↥(algebraicClosure ℚ ℂ_[p])) V) (P : Dᵐᵒᵖ →+* Module.End ℂ_[p] H)
    (e : TensorProduct (↥(algebraicClosure ℚ ℂ_[p])) ℂ_[p] V ≃ₗ[ℂ_[p]] H)
    (v : ((↥(algebraicClosure ℚ ℂ_[p])) × (↥(algebraicClosure ℚ ℂ_[p]))) ≃ₗ[(↥(algebraicClosure ℚ ℂ_[p]))] V) (c₁ : (↥(algebraicClosure ℚ ℂ_[p]))) (w : Module.Basis (Fin 2) ℂ_[p] H)
    (ρ : D → Matrix (Fin 2) (Fin 2) ℂ_[p])
    (rows : ∀ d, ρ d = (LinearMap.toMatrix w w (P (MulOpposite.op d))).transpose)
    (pull : M → Module.End ℂ_[p] H) (c₀ cF : M) (sF : R)
    (actual₀ : pull c₀ = P (MulOpposite.op (inclD β)))
    (actualF : pull cF = P (MulOpposite.op (inclD sF)))
    (J : ℕ → Type) (A : ∀ m, J m → Matrix (Fin 2) (Fin 2) ℂ_[p])
    (s : S) (a : S → ℂ_[p]) (C B : S → Matrix (Fin 2) (Fin 2) ℂ_[p])
    (U : Matrix (Fin 2) (Fin 2) ℂ_[p])
    (realize : U = ρ (inclD sF))
    (sign : a s = -(algebraMap (↥(algebraicClosure ℚ ℂ_[p])) ℂ_[p] c₁))
    (long : (LinearMap.toMatrix (((Module.Basis.finTwoProd (↥(algebraicClosure ℚ ℂ_[p]))).map v).baseChange ℂ_[p])
      w e.toLinearMap).transpose = C s)
    (pair : C s * B s = 1)
    (X₀ : Matrix (Fin 2) (Fin 2) ℂ_[p])
    (hx : X₀ = (!![(v.symm (T lift (v (1,0)))).1, (v.symm (T lift (v (1,0)))).2;
                  (v.symm (T lift (v (0,1)))).1, (v.symm (T lift (v (0,1)))).2] :
                  Matrix (Fin 2) (Fin 2) (↥(algebraicClosure ℚ ℂ_[p]))).map (algebraMap (↥(algebraicClosure ℚ ℂ_[p])) ℂ_[p]))
    (grow : Commute (ρ (inclD β)) U ∧ ∀ N : ℕ, ∃ m ≥ N, ∃ j : J m, ∃ l : J (m + 1),
      IsUnit (A m j * 1) ∧ A (m + 1) l = U * A m j ∧
      A m j * 1 * X₀ = ρ (inclD β) * (A m j * 1) ∧ A m j * 1 = U ^ m * (B s * 1))
    (embed : Function.Injective inclD)
    (b : Module.Basis (Fin 2) (↥(algebraicClosure ℚ ℂ_[p])) V)
    (b₀ c : ℤ) (rel : π₀ ^ 2 + (b₀ : O) * π₀ + (c : O) = 0) (N : ℕ),
    (
    sp π₀ = β ∧ π₀ = lift ∧ (∀ z : ℤ, π₀ ≠ (z : O)) ∧
      (∀ x, e ((T π₀).baseChange ℂ_[p] x) = P (MulOpposite.op (ι α)) (e x)) ∧
      ∃ m ≥ N, ∃ j : J m, ∃ l : J (m+1),
        IsUnit (A m j) ∧ A (m+1) l = U * A m j ∧
        A m j = U ^ m * B s ∧ A (m+1) l = U ^ (m+1) * B s) ∧
    ∃ (u : E) (j : D) (q : ℚ), u ≠ 0 ∧ σ u = -u ∧ j ≠ 0 ∧
      (∀ x : E, j * ι x = ι (σ x) * j) ∧ q ≠ 0 ∧ j ^ 2 = algebraMap ℚ D q ∧
      (∀ z : D, ∃ x y : E, z = ι x + ι y * j) ∧
      (∀ a : ↥(algebraicClosure ℚ ℂ_[p]), a ≠ -a →
      (∀ x : H, P (MulOpposite.op (ι u)) (P (MulOpposite.op (ι u)) x) =
        (algebraMap (↥(algebraicClosure ℚ ℂ_[p])) ℂ_[p] a) ^ 2 • x) →
      (∀ r : ℂ_[p], ¬ ∀ x : H, P (MulOpposite.op (ι u)) x = r • x) →
      (∀ z : ℚ, ι α ≠ algebraMap ℚ D z) ∧
      ∃ d : Module.Basis (Fin 2) (↥(algebraicClosure ℚ ℂ_[p])) V,
        P (MulOpposite.op (ι u)) (((d.baseChange ℂ_[p]).map e) 0) =
          algebraMap (↥(algebraicClosure ℚ ℂ_[p])) ℂ_[p] a • (((d.baseChange ℂ_[p]).map e) 0) ∧
        P (MulOpposite.op (ι u)) (((d.baseChange ℂ_[p]).map e) 1) =
          (-algebraMap (↥(algebraicClosure ℚ ℂ_[p])) ℂ_[p] a) • (((d.baseChange ℂ_[p]).map e) 1) ∧
        Algebra.trdeg (↥(algebraicClosure ℚ ℂ_[p]))
          (IntermediateField.adjoin (↥(algebraicClosure ℚ ℂ_[p]))
            (Set.range fun r : D × Fin 2 × Fin 2 =>
              LinearMap.toMatrix ((b.baseChange ℂ_[p]).map e) ((b.baseChange ℂ_[p]).map e)
                (P (MulOpposite.op r.1)) r.2.1 r.2.2)) ≤ 1) := by
  intro E D H V O R S M X Y Z _ _ _ _ _ _ _ p _ _ _ _ _ κ χ dimE dimD ι σ nontriv inv
    _ _ _ sp inj generic act faithful inclD π₀ lift β α red chosen r f surj natural powers ns
    T P e v c₁ w ρ rows pull c₀ cF sF actual₀ actualF J A s a C B U realize sign long pair
    X₀ hx grow embed b b₀ c rel N
  have existsRight : ∃ W, U * W = 1 := by
    obtain ⟨m, hm, j, _, unit, _, _, reading⟩ := grow.2 1
    obtain ⟨z, hz⟩ := unit
    have h := z.mul_inv
    rw [hz, reading] at h
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hm)
    | succ k =>
      refine ⟨U ^ k * (B s * 1) * (↑(z⁻¹) : Matrix (Fin 2) (Fin 2) ℂ_[p]), ?_⟩
      rw [pow_succ'] at h
      simpa only [mul_assoc] using h
  obtain ⟨W, right⟩ := existsRight
  exact subfamilyJoint p κ χ dimE dimD ι σ nontriv inv sp inj generic act faithful inclD
    π₀ lift β α red chosen r f surj natural powers ns T P e v c₁ w ρ rows pull c₀ cF sF
    actual₀ actualF J A s a C B U W realize sign long pair right X₀ hx grow embed b b₀ c rel N

end Q484.Height.GeoN29
