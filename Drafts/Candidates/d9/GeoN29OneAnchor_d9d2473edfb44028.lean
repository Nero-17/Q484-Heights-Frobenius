import GeoN29NormalizedPull
import GeoN29LongInverse
import GeoN29ShortDirect
import GeoN29MarkedFrame

namespace Q484.Height.GeoN29

theorem oneAnchor {k L V H E D S R M O X Y Z : Type}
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
    (g : H ≃ₗ[L] TensorProduct k L V)
    (v : (k × k) ≃ₗ[k] V) (c : k) (w : Module.Basis (Fin 2) L H)
    (ρ : D → Matrix (Fin 2) (Fin 2) L)
    (rows : ∀ d, ρ d = (LinearMap.toMatrix w w (P (MulOpposite.op d))).transpose)
    (pull : M → Module.End L H) (c₀ cF : M) (sF : R)
    (actual₀ : pull c₀ = P (MulOpposite.op (inclD β)))
    (actualF : pull cF = P (MulOpposite.op (inclD sF)))
    (J : ℕ → Type) (A : ∀ m, J m → Matrix (Fin 2) (Fin 2) L)
    (s : S) (a : S → L) (C B : S → Matrix (Fin 2) (Fin 2) L)
    (U W : Matrix (Fin 2) (Fin 2) L)
    (realize : U = ρ (inclD sF))
    (sign : a s = -(algebraMap k L c))
    (pair : C s * B s = 1) (right : U * W = 1)
    (X₀ : Matrix (Fin 2) (Fin 2) L)
    (hx : X₀ = (!![(v.symm (T lift (v (1,0)))).1, (v.symm (T lift (v (1,0)))).2;
                  (v.symm (T lift (v (0,1)))).1, (v.symm (T lift (v (0,1)))).2] :
                  Matrix (Fin 2) (Fin 2) k).map (algebraMap k L))
    (F : H ≃ₗ[L] H) (hf : F.toLinearMap = pull cF)
    (Rpull : ∀ m, J m → H →ₗ[L] TensorProduct k L V)
    (N : ℕ)
    (real : ∀ m ≥ N, ∀ j : J m,
      A m j = (LinearMap.toMatrix w (((Module.Basis.finTwoProd k).map v).baseChange L)
        (Rpull m j)).transpose ∧ g.toLinearMap = (Rpull m j).comp (F.symm.toLinearMap ^ m))
    (grow : Commute (ρ (inclD β)) U ∧ ∃ m ≥ N, ∃ j : J m, ∃ l : J (m + 1),
      IsUnit (A m j * 1) ∧ A (m + 1) l = U * A m j ∧
      A m j * 1 * X₀ = ρ (inclD β) * (A m j * 1) ∧ A m j * 1 = U ^ m * (B s * 1)) :
    sp π₀ = β ∧ π₀ = lift ∧ (∀ z : ℤ, π₀ ≠ (z : O)) ∧
      (∀ x, g.symm ((T π₀).baseChange L x) = P (MulOpposite.op (ι α)) (g.symm x)) ∧
      ∃ m ≥ N, ∃ j : J m, ∃ l : J (m+1),
        IsUnit (A m j) ∧ A (m+1) l = U * A m j ∧
        A m j = U ^ m * B s ∧ A (m+1) l = U ^ (m+1) * B s := by
  obtain ⟨comm, m, hm, j, l, unit, step, sq, reading⟩ := grow
  simp only [mul_one] at unit sq reading
  obtain ⟨row, intrinsic⟩ := real m hm j
  have uf : U = (LinearMap.toMatrix w w F.toLinearMap).transpose := by
    rw [hf, actualF, realize, rows]
  have normalized := normalizedPull v w g F J A Rpull U W m j right uf row intrinsic
  have long := (longInverse v w g s C B J A U W m j right pair normalized reading).2
  obtain ⟨b, _, _, forward, convertRows⟩ := shortDirect (O := O) v c w g.symm s a C sign long
  obtain ⟨_, _, _, square⟩ := convertRows T lift (fun _ => Unit) (fun _ _ => A m j)
    X₀ (ρ (inclD β)) U hx comm ⟨m, (), sq⟩
  have nextRead : A (m+1) l = U ^ (m+1) * B s := by
    rw [step, reading, pow_succ', mul_assoc]
  let I : ℕ → Type := fun t => {i : J t // A t i = U ^ t * B s}
  let D₀ : ∀ t, I t → Matrix (Fin 2) (Fin 2) L := fun t i => A t i.val
  have left : W * U = 1 := mul_eq_one_comm.mp right
  have anchor : ∀ t (i : I t), W ^ t * D₀ t i = B s := by
    intro t i
    change W ^ t * A t i.val = B s
    rw [i.property, ← mul_assoc, pow_mul_pow_eq_one t left, one_mul]
  have result := markedFrame sp inj generic act faithful inclD ι π₀ lift β α red chosen r f surj
    natural powers ns T P g.symm b w ρ rows pull c₀ cF sF actual₀ actualF I D₀ s a C B U W
    realize forward pair right (m+1) ⟨l, nextRead⟩ (anchor _ _)
    (fun t i => (anchor t i).trans (anchor (m+1) ⟨l, nextRead⟩).symm)
    ⟨comm, m, ⟨j, reading⟩, square⟩
  exact ⟨result.1, result.2.1, result.2.2.1, result.2.2.2, m, hm, j, l, unit, step, reading, nextRead⟩

end Q484.Height.GeoN29
