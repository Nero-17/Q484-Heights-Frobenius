import Mathlib

namespace Q484.Tensor

theorem earlyN5BoxKernel48 {T Y W X V E F : Type}
    [Fintype T] [Fintype Y] [Fintype W] [Fintype X]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (N k R boundary : ℕ)
    (e : (T × Y × W × (Fin k → Fin N)) ≃ X)
    (basis : Module.Basis X ℂ V)
    (tensor : V →ₗ[ℂ] E) (stack : V →ₗ[ℂ] F) (S : Submodule ℂ V)
    (hquot : Module.finrank ℂ (V ⧸ S) = Module.finrank ℂ (LinearMap.range stack))
    (hbudget : R^18 * Module.finrank ℂ (LinearMap.range tensor) ≤
      R^18 * Module.finrank ℂ (LinearMap.range stack) + boundary) :
    Module.finrank ℂ V = Fintype.card X ∧
    Fintype.card X = Fintype.card T * (Fintype.card Y * (Fintype.card W * N^k)) ∧
    Module.finrank ℂ (LinearMap.range stack) + Module.finrank ℂ S = Fintype.card X ∧
    R^18 * Module.finrank ℂ S ≤ R^18 * Module.finrank ℂ (LinearMap.ker tensor) + boundary ∧
    ∀ (delta : Matrix X X ℂ) (scale : ℝ),
      scale * (delta.rank : ℝ) ≤ (Fintype.card X : ℝ) →
      scale * (delta.rank : ℝ) ≤
        (Module.finrank ℂ (LinearMap.range stack) : ℝ) + (Module.finrank ℂ S : ℝ) := by
  have hdim := Module.finrank_eq_card_basis basis
  have hsum := S.finrank_quotient_add_finrank
  rw [hquot] at hsum
  have hcard := hsum.trans hdim
  refine ⟨hdim, ?_, hcard, ?_, ?_⟩
  · rw [← Fintype.card_congr e]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  · have h := congrArg (fun n : ℕ => R^18 * n)
      (hsum.trans tensor.finrank_range_add_finrank_ker.symm)
    simp only [Nat.mul_add] at h
    omega
  · intro delta scale h
    rw [← Nat.cast_add, hcard]
    exact h

end Q484.Tensor
