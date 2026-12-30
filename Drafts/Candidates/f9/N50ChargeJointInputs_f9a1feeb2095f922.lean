import Q484.Criterion.PairedModel
namespace Q484.TraceFull
open scoped Classical
theorem n50ChargeJointInputs : (∀ (countBound Kdim : ℝ), let K := max Kdim (max 12 (3 * ((⌈max 1 (countBound+2)⌉₊ : ℝ) + 3))); (∀ (A : ℝ) (U degree : ℕ) (Terms : Type) [Fintype Terms], 3 ≤ U → degree ≤ 2^U → (Fintype.card Terms : ℝ) ≤ (2 : ℝ)^((A+2)*(U:ℝ)) → 3 * (Real.log (Fintype.card (Q484.Criterion.PairedIndex (2^U) degree Terms)) / Real.log 2) ≤ (3 * ((⌈max 1 (A+2)⌉₊ : ℝ) + 3)) * (U : ℝ)) → ∀ (U degree : ℕ) (Terms : Type) [Fintype Terms], 40 ≤ U → degree ≤ 2^U → K ≤ (U:ℝ)^3 → (Fintype.card Terms ≤ 2^U ∨ (Fintype.card Terms : ℝ) ≤ (2:ℝ)^((countBound+2)*(U:ℝ))) → 3 ≤ K ∧ Kdim ≤ K ∧ K ≤ (U:ℝ)^3 ∧ 0 ≤ K*(U:ℝ) ∧ 3 * (Real.log (Fintype.card (Q484.Criterion.PairedIndex (2^U) degree Terms)) / Real.log 2) ≤ K*(U:ℝ)) → ∀ (countBound Kdim : ℝ), let K := max Kdim (max 12 (3 * ((⌈max 1 (countBound+2)⌉₊ : ℝ) + 3))); (∀ (A : ℝ) (U degree : ℕ) (Terms : Type) [Fintype Terms], 3 ≤ U → degree ≤ 2^U → (Fintype.card Terms : ℝ) ≤ (2 : ℝ)^((A+2)*(U:ℝ)) → 3 * (Real.log (Fintype.card (Q484.Criterion.PairedIndex (2^U) degree Terms)) / Real.log 2) ≤ (3 * ((⌈max 1 (A+2)⌉₊ : ℝ) + 3)) * (U : ℝ)) → ∀ (U degree : ℕ) (Terms : Type) [Fintype Terms], 40 ≤ U → degree ≤ 2^U → K ≤ (U:ℝ)^3 → (Fintype.card Terms ≤ 2^U ∨ (countBound+2 ≤ (U:ℝ) ∧ (Fintype.card Terms : ℝ) ≤ (2:ℝ)^((countBound+2)*(U:ℝ)))) → Fintype.card Terms ≤ 2^(U^2) ∧ 3 ≤ K ∧ Kdim ≤ K ∧ K ≤ (U:ℝ)^3 ∧ 0 ≤ K*(U:ℝ) ∧ 3 * (Real.log (Fintype.card (Q484.Criterion.PairedIndex (2^U) degree Terms)) / Real.log 2) ≤ K*(U:ℝ) := by
  intro common countBound Kdim K paired U degree Terms instTerms hu hd hk hterms
  constructor
  · rcases hterms with hfirst | ⟨hthreshold, hsecond⟩
    · exact hfirst.trans (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) U))
    · have hsum : (countBound + 2) * (U : ℝ) ≤ ((U^2 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, pow_two]
        exact mul_le_mul_of_nonneg_right hthreshold (Nat.cast_nonneg _)
      have hfinal := hsecond.trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hsum)
      rw [Real.rpow_natCast] at hfinal
      exact_mod_cast hfinal
  · exact common countBound Kdim paired U degree Terms hu hd hk
      (hterms.imp id (fun h => h.2))
end Q484.TraceFull
