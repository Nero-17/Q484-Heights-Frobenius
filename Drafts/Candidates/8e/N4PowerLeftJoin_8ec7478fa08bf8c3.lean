import Mathlib

open scoped Matrix.Norms.L2Operator in
theorem Q484.TraceFull.n4PowerLeftJoin :
∀ (absorb : ∀ (M : ℕ → ℕ), Filter.Tendsto M Filter.atTop Filter.atTop →
  ∀ (C : ℝ) (d : ℕ), ∀ᶠ j in Filter.atTop, ∀ x : ℝ,
    Real.logb 2 (max 1 x) ≤ C * (M j : ℝ)^d → x ≤ (2 : ℝ)^(M j ^ (d+1)))
  (entry : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℂ) (budget : ℝ), ‖A‖ ≤ budget → ∀ i j, ‖A i j‖ ≤ budget)
  (M : ℕ → ℕ), Filter.Tendsto M Filter.atTop Filter.atTop →
  ∀ (C : ℝ) (d : ℕ), ∀ᶠ j in Filter.atTop,
    ∀ (stations dim copies rep core : ℕ)
      (left : Matrix ((Fin stations → Fin 2) × Fin dim) (Fin copies × (Fin rep × Fin core)) ℂ),
      Real.logb 2 (max 1 ‖left‖) ≤ C * (M j : ℝ)^d →
      ∀ i l, ‖left i l‖ ≤ (2 : ℝ)^(M j ^ (d+1)) := by
  intro absorb entry M hM C d
  filter_upwards [absorb M hM C d] with j hj
  intro stations dim copies rep core left hleft
  exact entry left _ (hj ‖left‖ hleft)
