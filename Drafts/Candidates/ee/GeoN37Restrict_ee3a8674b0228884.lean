import Mathlib

namespace Q484.Height.GeoN37

theorem restrictField {E D L V : Type} [Field E] [DivisionRing D] [Field L]
    [AddCommGroup V] [Module L V]
    [Algebra ℚ E] [Algebra ℚ D] [Algebra ℚ L]
    (ι : E →ₐ[ℚ] D) (ρ : Dᵐᵒᵖ →ₐ[ℚ] Module.End L V) :
    ∃ κ : E →ₐ[ℚ] Dᵐᵒᵖ, (∀ x : E, κ x = MulOpposite.op (ι x)) ∧
      ∀ x : E, (ρ.comp κ) x = ρ (MulOpposite.op (ι x)) := by
  have hc : ∀ x y : E, Commute (ι x) (ι y) := by
    intro x y
    change ι x * ι y = ι y * ι x
    rw [← map_mul, ← map_mul, mul_comm x y]
  exact ⟨ι.toOpposite hc, fun _ => rfl, fun _ => rfl⟩

end Q484.Height.GeoN37
