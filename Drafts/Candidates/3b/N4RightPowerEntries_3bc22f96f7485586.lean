import Mathlib

namespace Q484.TraceFull
open scoped Matrix.Norms.L2Operator
open Filter

theorem n4RightPowerEntries :
∀ (absorb : ∀ (M : ℕ → ℕ), Filter.Tendsto M Filter.atTop Filter.atTop →
  ∀ (C : ℝ) (d : ℕ), ∀ᶠ j in Filter.atTop, ∀ x : ℝ,
    Real.logb 2 (max 1 x) ≤ C * (M j : ℝ)^d → x ≤ (2 : ℝ)^(M j ^ (d+1)))
  (entry : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℂ) (budget : ℝ), ‖A‖ ≤ budget → ∀ i j, ‖A i j‖ ≤ budget)
  (M : ℕ → ℕ), Filter.Tendsto M Filter.atTop Filter.atTop →
  ∀ (C : ℝ) (d : ℕ), ∀ᶠ j in Filter.atTop,
  ∀ (copies rep core steps dim : ℕ)
    (right : Matrix (Fin copies × (Fin rep × Fin core)) ((Fin steps → Fin 2) × Fin dim) ℂ),
    Real.logb 2 (max 1 ‖right‖) ≤ C * (M j : ℝ)^d →
    ∀ i l, ‖right i l‖ ≤ (2 : ℝ)^(M j ^ (d+1)) := by
  intro absorb entry M hM C d
  filter_upwards [absorb M hM C d] with j bound
  intro copies rep core steps dim right hright
  exact entry right ((2 : ℝ)^(M j ^ (d+1))) (bound ‖right‖ hright)

end Q484.TraceFull
