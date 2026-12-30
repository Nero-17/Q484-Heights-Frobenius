import Mathlib

namespace Q484.Height.GeoN29

theorem oppositeTransport {E D L V : Type} [Field E] [DivisionRing D] [Field L]
    [AddCommGroup V] [Module L V] [Algebra ℚ E] [Algebra ℚ D] [Algebra ℚ L]
    [Algebra ℚ (Module.End L V)]
    (ι : E →ₐ[ℚ] D) (σ : E ≃+* E) (inv : Function.Involutive σ)
    (j : D) (hj : j ≠ 0) (swap : ∀ x : E, j * ι x = ι (σ x) * j)
    (ρ : Dᵐᵒᵖ →ₐ[ℚ] Module.End L V) :
    let f : Dᵐᵒᵖ →+* Module.End L V := ρ.toRingHom
    letI : Algebra ℚ (Module.End L V) := Algebra.compHom (Module.End L V) (algebraMap ℚ L)
    ∃ (κ : E →ₐ[ℚ] Dᵐᵒᵖ) (ψ : Dᵐᵒᵖ →ₐ[ℚ] Module.End L V),
      (∀ x : E, κ x = MulOpposite.op (ι x)) ∧
      ψ.toRingHom = f ∧
      (∀ x : E, (ψ.comp κ) x = f (MulOpposite.op (ι x))) ∧
      MulOpposite.op j ≠ 0 ∧
      ∀ x : E, MulOpposite.op j * κ x = κ (σ x) * MulOpposite.op j := by
  let f : Dᵐᵒᵖ →+* Module.End L V := ρ.toRingHom
  letI : Algebra ℚ (Module.End L V) := Algebra.compHom (Module.End L V) (algebraMap ℚ L)
  have hc : ∀ x y : E, Commute (ι x) (ι y) := by
    intro x y
    change ι x * ι y = ι y * ι x
    rw [← map_mul, ← map_mul, mul_comm x y]
  have h : f.comp (algebraMap ℚ Dᵐᵒᵖ) = algebraMap ℚ (Module.End L V) :=
    Subsingleton.elim _ _
  let ψ : Dᵐᵒᵖ →ₐ[ℚ] Module.End L V :=
    { f with commutes' := fun q => DFunLike.congr_fun h q }
  refine ⟨ι.toOpposite hc, ψ, fun _ => rfl, rfl, fun _ => rfl, ?_, ?_⟩
  · intro he
    exact hj (congrArg MulOpposite.unop he)
  · intro x
    change MulOpposite.op j * MulOpposite.op (ι x) =
      MulOpposite.op (ι (σ x)) * MulOpposite.op j
    rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, swap (σ x), inv x]

end Q484.Height.GeoN29
