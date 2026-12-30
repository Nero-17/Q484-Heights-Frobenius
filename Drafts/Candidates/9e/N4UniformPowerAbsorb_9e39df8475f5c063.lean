import Mathlib

theorem Q484.TraceFull.n4UniformPowerAbsorb : ∀ (M : ℕ → ℕ), Filter.Tendsto M Filter.atTop Filter.atTop →
  ∀ (C : ℝ) (d : ℕ), ∀ᶠ j in Filter.atTop, ∀ x : ℝ,
    Real.logb 2 (max 1 x) ≤ C * (M j : ℝ)^d → x ≤ (2 : ℝ)^(M j ^ (d+1)) := by
  intro M hM C d
  have hC : ∀ᶠ j in Filter.atTop, C ≤ (M j : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hM).eventually (Filter.eventually_ge_atTop C)
  filter_upwards [hC] with j hj
  intro x hx
  have bound : Real.logb 2 (max 1 x) ≤ ((M j ^ (d+1) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, pow_succ, mul_comm]
    exact hx.trans (mul_le_mul_of_nonneg_right hj (by positivity))
  have hp : 0 < max 1 x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hr := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hp).mp bound
  rw [Real.rpow_natCast] at hr
  exact (le_max_right _ _).trans hr
