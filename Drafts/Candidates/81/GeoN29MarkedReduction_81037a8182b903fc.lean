import Mathlib

namespace Q484.Height.GeoN29

theorem markedReduction {O S X Y Z E D : Type} [Ring O] [Ring S]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Field E] [DivisionRing D] [Algebra ℚ E] [Algebra ℚ D]
    (sp : O →+* S) (inj : Function.Injective sp)
    (generic : O →+* AddMonoid.End X) (act : S →+* AddMonoid.End Z)
    (faithful : Function.Injective act) (inclD : S →+* D) (ι : E →ₐ[ℚ] D)
    (π₀ lift : O) (β : S) (α : E) (red : sp lift = β) (chosen : inclD β = ι α)
    (r : X →+ Y) (f : Y ≃+ Z) (surj : Function.Surjective r)
    (natural : ∀ (d : O) (x : X), f (r (generic d x)) = act (sp d) (f (r x)))
    (powers : ∀ (m : ℕ) (x : X), f (r ((generic π₀ ^ m) x)) = (act β ^ m) (f (r x)))
    (ns : ∀ n : ℤ, act β ≠ (n : AddMonoid.End Z)) :
    sp π₀ = β ∧ π₀ = lift ∧ (inclD.comp sp) π₀ = ι α ∧ ∀ n : ℤ, π₀ ≠ (n : O) := by
  have eq : sp π₀ = β := by
    apply faithful
    ext z
    obtain ⟨y, rfl⟩ := f.surjective z
    obtain ⟨x, rfl⟩ := surj y
    have h := powers 1 x
    rw [pow_one, pow_one] at h
    exact (natural π₀ x).symm.trans h
  refine ⟨eq, inj (eq.trans red.symm), (congrArg inclD eq).trans chosen, ?_⟩
  intro n hn
  apply ns n
  rw [← eq, hn, map_intCast, map_intCast]

end Q484.Height.GeoN29
