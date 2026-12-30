import Mathlib
open MvPolynomial
namespace Q484.Quant
theorem ft16ChosenMaximum :
  ∀ {ι : Type} (q Q : MvPolynomial ι ℤ) (H : ℝ) (d : ℕ),
  2 ≤ H → (∀ m, |(q.coeff m : ℝ)| ≤ H ^ d) →
  (Q = q ∨ Q = q + q) →
  ((∃ m, 2 ≤ (q.coeff m).natAbs) → Q = q) →
  (∃ m, 2 ≤ (Q.coeff m).natAbs) →
  ∃ i ∈ Q.support, 2 ≤ |(Q.coeff i : ℝ)| ∧
    (∀ m, |(Q.coeff m : ℝ)| ≤ |(Q.coeff i : ℝ)|) ∧
    |(Q.coeff i : ℝ)| ≤ H ^ (d + 1) ∧
    (Q ≠ q → |(Q.coeff i : ℝ)| = 2) ∧
    (Q = q → |(Q.coeff i : ℝ)| ≤ H ^ d) := by
  classical
  intro ι q Q H d hH hq hchoice hkeep hlarge
  have castAbs (x : ℤ) : (x.natAbs : ℝ) = |(x : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  obtain ⟨j, hj⟩ := hlarge
  have hj' : (2 : ℝ) ≤ |(Q.coeff j : ℝ)| := by
    rw [← castAbs]
    exact_mod_cast hj
  have hjmem : j ∈ Q.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h
    simp [h] at hj'
    <;> linarith
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Q.support
    (fun m => |(Q.coeff m : ℝ)|) ⟨j, hjmem⟩
  have hlo : (2 : ℝ) ≤ |(Q.coeff i : ℝ)| := hj'.trans (hmax j hjmem)
  have hu (h : Q = q) : |(Q.coeff i : ℝ)| ≤ H ^ d := by
    rw [h]
    exact hq i
  have he (hne : Q ≠ q) : |(Q.coeff i : ℝ)| = 2 := by
    have hsmall : (q.coeff i).natAbs < 2 :=
      lt_of_not_ge (fun h => hne (hkeep ⟨i,h⟩))
    have h1 : |(q.coeff i : ℝ)| ≤ 1 := by
      rw [← castAbs]
      have hnat : (q.coeff i).natAbs ≤ 1 := by omega
      exact_mod_cast hnat
    apply le_antisymm _ hlo
    rw [hchoice.resolve_left hne, MvPolynomial.coeff_add, Int.cast_add,
      ← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  refine ⟨i, hi, hlo, ?_, ?_, he, hu⟩
  · intro m
    by_cases hm : m ∈ Q.support
    · exact hmax m hm
    · have hz : Q.coeff m = 0 := by
        by_contra h
        exact hm (MvPolynomial.mem_support_iff.mpr h)
      simpa only [hz, Int.cast_zero, abs_zero] using (abs_nonneg (Q.coeff i : ℝ))
  · have hp : 1 ≤ H ^ d := one_le_pow₀ (by linarith)
    rw [pow_succ]
    by_cases h : Q = q
    · exact (hu h).trans (le_mul_of_one_le_right (by linarith) (by linarith))
    · rw [he h]
      exact hH.trans (le_mul_of_one_le_left (by linarith) hp)
end Q484.Quant
