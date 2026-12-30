import EarlyN5DigitTable25
import Q484.Compression.DistinguishedLift
import Q484.Compression.FullStationDefs

namespace Q484.Unnumbered20
open Q484.Smooth Q484.Compression

theorem earlyN5DigitJoint25 {H m s N k : ℕ} [NeZero N]
    {I Y : Type} [Fintype I] [Fintype Y] [DecidableEq Y]
    (e : I ≃ Fin H × Y) (x : ℝ) (t : Fin (m*s) × Bool) (base r : ℕ) (hm : 0 < base)
    (hr : (2 : ℤ)^r * (⌊x^3/2⌋₊ : ℤ) < (base : ℤ)^k)
    (column : ∀ (digits : ℕ → Fin k → ℤ),
    (∀ a ∈ Finset.range (2*⌊x^3/2⌋₊+1),
      (2 : ℤ)^r * kernelFreq ⌊x^3/2⌋₊ a =
        ∑ j, ∏ l, digitFactor base (digits a j) j l) →
    ∀ (w : ℕ → ℂ) (i y : Fin m → Fin N),
    (fullTranslation N x t w (fun a => (2 : ℤ)^r * kernelFreq ⌊x^3/2⌋₊ a) *
      tensorWave (Fin m) N) i y =
    (∑ a ∈ Finset.range (2*⌊x^3/2⌋₊+1), w a *
      bitCharacter (∑ j, ∏ l, digitFactor base (digits a j) j l)
        ((y (gridActive t)).val / (N : ℝ))) * tensorWave (Fin m) N i y)
    (rankInput : 0 < base → (2 : ℤ)^r * (⌊x^3/2⌋₊ : ℤ) < (base : ℤ)^k → 
    ∃ digits : ℕ → Fin k → ℤ,
      ∀ a ∈ Finset.range (2*⌊x^3/2⌋₊+1),
        (∀ j, (digits a j).natAbs < base) ∧
        (∀ j i, (digitFactor base (digits a j) j i).natAbs ≤ base) ∧
        (2 : ℤ)^r * kernelFreq ⌊x^3/2⌋₊ a =
          ∑ j, ∏ i, digitFactor base (digits a j) j i ∧
        ∀ (A B : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix Y Y ℂ) (b : ℕ),
          let w := digitLetters base (digits a)
          (∀ c ∈ w, (A c - B c).rank ≤ b) →
          ((w.map A).prod - (w.map B).prod).rank ≤ k * (3 * 2^k) * b ∧
          (distinguishedLift e (w.map A).prod - distinguishedLift e (w.map B).prod).rank ≤
            H * (k * (3 * 2^k) * b)) :
    ∃ digits : ℕ → Fin k → ℤ,
      (∀ (w : ℕ → ℂ) (i y : Fin m → Fin N),
    (fullTranslation N x t w (fun a => (2 : ℤ)^r * kernelFreq ⌊x^3/2⌋₊ a) *
      tensorWave (Fin m) N) i y =
    (∑ a ∈ Finset.range (2*⌊x^3/2⌋₊+1), w a *
      bitCharacter (∑ j, ∏ l, digitFactor base (digits a j) j l)
        ((y (gridActive t)).val / (N : ℝ))) * tensorWave (Fin m) N i y) ∧
      ∀ a ∈ Finset.range (2*⌊x^3/2⌋₊+1),
        (∀ j, (digits a j).natAbs < base) ∧
        (∀ j i, (digitFactor base (digits a j) j i).natAbs ≤ base) ∧
        (2 : ℤ)^r * kernelFreq ⌊x^3/2⌋₊ a =
          ∑ j, ∏ i, digitFactor base (digits a j) j i ∧
        ∀ (A B : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix Y Y ℂ) (b : ℕ),
          let w := digitLetters base (digits a)
          (∀ c ∈ w, (A c - B c).rank ≤ b) →
          ((w.map A).prod - (w.map B).prod).rank ≤ k * (3 * 2^k) * b ∧
          (distinguishedLift e (w.map A).prod - distinguishedLift e (w.map B).prod).rank ≤
            H * (k * (3 * 2^k) * b) := by
  obtain ⟨digits, h⟩ := rankInput hm hr
  exact ⟨digits, column digits (fun a ha => (h a ha).2.2.1), h⟩

end Q484.Unnumbered20
