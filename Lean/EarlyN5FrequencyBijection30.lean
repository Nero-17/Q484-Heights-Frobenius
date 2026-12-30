import Mathlib

namespace Q484.Unnumbered20

theorem earlyN5FrequencyBijection30 (n : ℕ) :
    (∀ a ∈ Finset.range (2*n+1), -(n : ℤ) ≤ (a : ℤ) - n ∧ (a : ℤ) - n ≤ n) ∧
    (∀ z : ℤ, -(n : ℤ) ≤ z → z ≤ n →
      ∃! a : ℕ, a ∈ Finset.range (2*n+1) ∧ (a : ℤ) - n = z) ∧
    (0 : ℤ) - n = -(n : ℤ) ∧ (n : ℤ) - n = 0 ∧
    ((↑(2*n) : ℤ) - n = n) := by
  refine ⟨?_, ?_, by omega, by omega, by omega⟩
  · intro a ha
    rw [Finset.mem_range] at ha
    omega
  · intro z hlo hhi
    refine ⟨(z + n).toNat, ?_, ?_⟩
    · constructor
      · exact Finset.mem_range.mpr (by omega)
      · omega
    · intro a ha
      rcases ha with ⟨_, he⟩
      omega

end Q484.Unnumbered20
