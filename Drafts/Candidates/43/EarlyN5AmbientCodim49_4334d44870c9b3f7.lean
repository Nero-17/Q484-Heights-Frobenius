import Mathlib

namespace Q484.Tensor

theorem earlyN5AmbientCodim49 {X V F : Type}
    [Fintype X] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup F] [Module ℂ F]
    (basis : Module.Basis X ℂ V) (box : Submodule ℂ V)
    (S : Submodule ℂ box) (stack : box →ₗ[ℂ] F)
    (hquot : Module.finrank ℂ (box ⧸ S) = Module.finrank ℂ (LinearMap.range stack)) :
    Fintype.card X = Module.finrank ℂ (LinearMap.range stack) + Module.finrank ℂ S +
      Module.finrank ℂ (V ⧸ box) ∧
    ∀ (p q : Module.End ℂ box) (delta : Matrix X X ℂ) (scale : ℝ),
      0 ≤ scale →
      Module.finrank ℂ (LinearMap.range (p - q)) ≤ delta.rank →
      scale * (delta.rank : ℝ) ≤ (Fintype.card X : ℝ) →
      scale * (Module.finrank ℂ (LinearMap.range (p - q)) : ℝ) ≤
        (Module.finrank ℂ (LinearMap.range stack) : ℝ) + (Module.finrank ℂ S : ℝ) +
          (Module.finrank ℂ (V ⧸ box) : ℝ) := by
  have inner := S.finrank_quotient_add_finrank
  rw [hquot] at inner
  have outer := box.finrank_quotient_add_finrank
  rw [Module.finrank_eq_card_basis basis, Nat.add_comm] at outer
  have total := outer.symm
  rw [← inner] at total
  refine ⟨total, ?_⟩
  intro p q delta scale hscale hrank hlift
  have h := (mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr hrank) hscale).trans hlift
  rw [total, Nat.cast_add, Nat.cast_add] at h
  exact h

end Q484.Tensor
