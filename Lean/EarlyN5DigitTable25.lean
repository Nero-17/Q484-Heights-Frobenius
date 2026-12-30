import Q484.Smooth.FlattenDigits
import Q484.Smooth.Kernel

namespace Q484.Unnumbered20

theorem earlyN5DigitTable25 (m k r : ℕ) (x : ℝ) (hm : 0 < m)
    (hr : (2 : ℤ)^r * (⌊x^3/2⌋₊ : ℤ) < (m : ℤ)^k) :
    ∃ digits : ℕ → Fin k → ℤ,
      ∀ a ∈ Finset.range (2*⌊x^3/2⌋₊+1),
        (∀ j, (digits a j).natAbs < m) ∧
        (∀ j i, (Q484.Smooth.digitFactor m (digits a j) j i).natAbs ≤ m) ∧
        (2 : ℤ)^r * Q484.Smooth.kernelFreq ⌊x^3/2⌋₊ a =
          ∑ j, ∏ i, Q484.Smooth.digitFactor m (digits a j) j i ∧
        (Q484.Smooth.digitLetters m (digits a)).length = k * (3 * 2^k) := by
  classical
  have rep (a : ℕ) (ha : a ∈ Finset.range (2*⌊x^3/2⌋₊+1)) :=
    Q484.Smooth.digitWord (k := k) hm ((2 : ℤ)^r * Q484.Smooth.kernelFreq ⌊x^3/2⌋₊ a)
      (by
        have h := lt_of_le_of_lt (Q484.Smooth.kernelFreq_scaled_le ⌊x^3/2⌋₊ a r ha) hr
        rw [← Int.natCast_natAbs] at h
        exact_mod_cast h)
  refine ⟨fun a => if ha : a ∈ Finset.range (2*⌊x^3/2⌋₊+1) then
    (rep a ha).choose else 0, ?_⟩
  intro a ha
  simp only [dif_pos ha]
  obtain ⟨hd, hf, he⟩ := (rep a ha).choose_spec
  exact ⟨hd, hf, he, Q484.Smooth.digitLetters_length m _⟩

end Q484.Unnumbered20
