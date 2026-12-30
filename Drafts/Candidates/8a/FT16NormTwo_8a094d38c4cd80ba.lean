import Mathlib

namespace Q484.Quant
open MvPolynomial

theorem ft16NormTwo :
    ∀ (ι : Type) (q : MvPolynomial ι ℤ), q ≠ 0 →
    ∃ Q : MvPolynomial ι ℤ,
      (Q = q ∨ Q = q + q) ∧
      ((∃ m, 2 ≤ (q.coeff m).natAbs) → Q = q) ∧
      Q ≠ 0 ∧ Q.totalDegree ≤ q.totalDegree ∧
      (∃ m, 2 ≤ (Q.coeff m).natAbs) ∧
      (∀ m, (Q.coeff m).natAbs ≤ 2 * (q.coeff m).natAbs) ∧
      ∀ (M : Type) [NormedField M] [IsUltrametricDist M] (z : ι → M),
        ‖eval z (MvPolynomial.map (algebraMap ℤ M) Q)‖ ≤
        ‖eval z (MvPolynomial.map (algebraMap ℤ M) q)‖ := by
  classical
  intro ι q hq
  by_cases h : ∃ m, 2 ≤ (q.coeff m).natAbs
  · refine ⟨q, Or.inl rfl, fun _ => rfl, hq, le_rfl, h, ?_, ?_⟩
    · intro m
      omega
    · intro M _ _ z
      exact le_rfl
  · have nz : ∃ m, q.coeff m ≠ 0 := by
      by_contra! hz
      apply hq
      ext m
      rw [hz, MvPolynomial.coeff_zero]
    obtain ⟨m, hm⟩ := nz
    refine ⟨q + q, Or.inr rfl, fun hh => (h hh).elim, ?_,
      (totalDegree_add _ _).trans (max_le le_rfl le_rfl), ⟨m, ?_⟩, ?_, ?_⟩
    · rw [← two_mul]
      exact mul_ne_zero (by norm_num) hq
    · rw [MvPolynomial.coeff_add]
      omega
    · intro n
      rw [MvPolynomial.coeff_add]
      omega
    · intro M _ _ z
      have ht : ‖(2 : M)‖ ≤ 1 := by
        simpa using IsUltrametricDist.norm_intCast_le_one M (2 : ℤ)
      rw [map_add, map_add, ← two_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) ht

end Q484.Quant
