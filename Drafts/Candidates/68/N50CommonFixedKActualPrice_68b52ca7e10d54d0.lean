import Q484.Criterion.PairedModel
namespace Q484.TraceFull
open scoped Classical
theorem n50CommonFixedKActualPrice : ∀ (countBound Kdim : ℝ), let K := max Kdim (max 12 (3 * ((⌈max 1 (countBound+2)⌉₊ : ℝ) + 3))); (∀ (A : ℝ) (U degree : ℕ) (Terms : Type) [Fintype Terms], 3 ≤ U → degree ≤ 2^U → (Fintype.card Terms : ℝ) ≤ (2 : ℝ)^((A+2)*(U:ℝ)) → 3 * (Real.log (Fintype.card (Q484.Criterion.PairedIndex (2^U) degree Terms)) / Real.log 2) ≤ (3 * ((⌈max 1 (A+2)⌉₊ : ℝ) + 3)) * (U : ℝ)) → ∀ (U degree : ℕ) (Terms : Type) [Fintype Terms], 40 ≤ U → degree ≤ 2^U → K ≤ (U:ℝ)^3 → (Fintype.card Terms ≤ 2^U ∨ (Fintype.card Terms : ℝ) ≤ (2:ℝ)^((countBound+2)*(U:ℝ))) → 3 ≤ K ∧ Kdim ≤ K ∧ K ≤ (U:ℝ)^3 ∧ 0 ≤ K*(U:ℝ) ∧ 3 * (Real.log (Fintype.card (Q484.Criterion.PairedIndex (2^U) degree Terms)) / Real.log 2) ≤ K*(U:ℝ) := by
  intro countBound Kdim K paired U degree Terms instTerms hu hd hk hterms
  have h12 : (12 : ℝ) ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : (3 : ℝ) ≤ K := le_trans (by norm_num : (3 : ℝ) ≤ 12) h12
  have hu3 : 3 ≤ U := by omega
  refine ⟨h3, le_max_left _ _, hk, mul_nonneg (by linarith) (Nat.cast_nonneg _), ?_⟩
  rcases hterms with hfirst | hsecond
  · have hcount : (Fintype.card Terms : ℝ) ≤ (2 : ℝ)^(((-1 : ℝ)+2)*(U:ℝ)) := by
      rw [show (-1 : ℝ)+2 = 1 by norm_num, one_mul, Real.rpow_natCast]
      exact_mod_cast hfirst
    refine (paired (-1) U degree Terms hu3 hd hcount).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [show (-1 : ℝ)+2 = 1 by norm_num, max_self, Nat.ceil_one]
    norm_num
    exact h12
  · refine (paired countBound U degree Terms hu3 hd hsecond).trans ?_
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Nat.cast_nonneg _)
end Q484.TraceFull
