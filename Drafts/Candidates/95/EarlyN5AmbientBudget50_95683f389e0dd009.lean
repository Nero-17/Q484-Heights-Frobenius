import Mathlib

namespace Q484.Tensor

theorem earlyN5AmbientBudget50 {X V E F : Type}
    [Fintype X] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (basis : Module.Basis X ℂ V) (box : Submodule ℂ V)
    (S : Submodule ℂ box) (stack : box →ₗ[ℂ] F) (ambient : V →ₗ[ℂ] E)
    (R boundary : ℕ)
    (hquot : Module.finrank ℂ (box ⧸ S) = Module.finrank ℂ (LinearMap.range stack))
    (hbudget : R^18 * Module.finrank ℂ (LinearMap.range (ambient.comp box.subtype)) ≤
      R^18 * Module.finrank ℂ (LinearMap.range stack) + boundary) :
    R^18 * Module.finrank ℂ S ≤ R^18 * Module.finrank ℂ (LinearMap.ker ambient) + boundary ∧
    R^18 * Fintype.card X ≤ R^18 * (Module.finrank ℂ (LinearMap.range stack) +
      Module.finrank ℂ (LinearMap.ker ambient) + Module.finrank ℂ (V ⧸ box)) + boundary := by
  have hsub : (LinearMap.ker (ambient.comp box.subtype)).map box.subtype ≤
      LinearMap.ker ambient := by
    rintro _ ⟨x, hx, rfl⟩
    exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hx)
  have hker := (Submodule.equivMapOfInjective box.subtype box.subtype_injective
    (LinearMap.ker (ambient.comp box.subtype))).finrank_eq.le.trans (Submodule.finrank_mono hsub)
  have hin := S.finrank_quotient_add_finrank
  rw [hquot] at hin
  have hsum := congrArg (fun n : ℕ => R^18 * n)
    (hin.trans (ambient.comp box.subtype).finrank_range_add_finrank_ker.symm)
  have hmono := Nat.mul_le_mul_left (R^18) hker
  simp only [Nat.mul_add] at hsum
  have hS : R^18 * Module.finrank ℂ S ≤
      R^18 * Module.finrank ℂ (LinearMap.ker ambient) + boundary := by omega
  refine ⟨hS, ?_⟩
  rw [← Module.finrank_eq_card_basis basis, ← box.finrank_quotient_add_finrank, ← hin]
  simp only [Nat.mul_add]
  omega

end Q484.Tensor
