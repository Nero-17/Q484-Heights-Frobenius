import Mathlib

namespace Q484.TraceFull
open scoped Matrix.Norms.L2Operator

theorem n4BlockPowerEntries :
∀ (absorb : ∀ (M : ℕ → ℕ), Filter.Tendsto M Filter.atTop Filter.atTop →
  ∀ (C : ℝ) (d : ℕ), ∀ᶠ j in Filter.atTop, ∀ x : ℝ,
    Real.logb 2 (max 1 x) ≤ C * (M j : ℝ)^d → x ≤ (2 : ℝ)^(M j ^ (d+1)))
  (entry : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℂ) (budget : ℝ), ‖A‖ ≤ budget → ∀ i j, ‖A i j‖ ≤ budget)
  (M : ℕ → ℕ), Filter.Tendsto M Filter.atTop Filter.atTop →
  ∀ (C : ℝ) (d : ℕ), ∀ᶠ j in Filter.atTop,
  ∀ (stations copies core : ℕ)
    (blocks : ℕ → Fin 2 → Fin copies → Matrix (Fin core) (Fin core) ℂ),
    (∀ k, k < stations → ∀ b a,
      Real.logb 2 (max 1 ‖blocks k b a‖) ≤ C * (M j : ℝ)^d) →
    ∃ extended : ℕ → Fin 2 → Fin copies → Matrix (Fin core) (Fin core) ℂ,
      (∀ k, k < stations → extended k = blocks k) ∧
      (∀ k, stations ≤ k → ∀ b a, extended k b a = 0) ∧
      ∀ k b a r l, ‖extended k b a r l‖ ≤ (2 : ℝ)^(M j ^ (d+1)) := by
  intro absorb entry M hM C d
  filter_upwards [absorb M hM C d] with j bound
  intro stations copies core blocks hblocks
  refine ⟨fun k => if k < stations then blocks k else 0, ?_, ?_, ?_⟩
  · intro k hk
    exact if_pos hk
  · intro k hk b a
    simp only [if_neg (Nat.not_lt.mpr hk), Pi.zero_apply]
  · intro k b a r l
    by_cases hk : k < stations
    · simp only [if_pos hk]
      exact entry (blocks k b a) _ (bound _ (hblocks k hk b a)) r l
    · simp only [if_neg hk, Pi.zero_apply,
        Matrix.zero_apply, norm_zero]
      positivity

end Q484.TraceFull
