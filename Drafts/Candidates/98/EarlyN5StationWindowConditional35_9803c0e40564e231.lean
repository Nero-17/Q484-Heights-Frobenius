import EarlyN5StationWitness34
import Q484.Smooth.WordLocal
import Q484.Smooth.Kernel
import Q484.Smooth.DigitWord

namespace Q484.Unnumbered20

theorem earlyN5StationWindowConditional35
    (extend : ∀ {I X : Type} (m k n : ℕ) (hm : 0 < m)
    (r : I → ℕ) (hs : ∀ i, (2 : ℤ)^(r i) * n < (m : ℤ)^k)
    (d : I → ℕ → Fin k → ℤ)
    (hd : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      (∀ j p, (Q484.Smooth.digitFactor m (d i a j) j p).natAbs ≤ m) ∧
      (2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a = ∑ j, ∏ p, Q484.Smooth.digitFactor m (d i a j) j p)
    (encode : I → ((Fin k → ℤ) ⊕ Finset (Fin k)) → X),
    ∃ digitsOf : I → ℤ → List X,
      (∀ i z, ∀ q ∈ digitsOf i z, ∃ l, Q484.Smooth.boundedLetter m l ∧ encode i l = q) ∧
      (∀ i z, |z| ≤ (2 : ℤ)^(r i) * n → ∃ v : Fin k → ℤ,
        (∀ j p, (Q484.Smooth.digitFactor m (v j) j p).natAbs ≤ m) ∧
        z = (∑ j, ∏ p, Q484.Smooth.digitFactor m (v j) j p) ∧
        digitsOf i z = (Q484.Smooth.digitLetters m v).map (encode i)) ∧
      (∀ i, ∀ a ∈ Finset.range (2*n+1),
        digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a) =
          (Q484.Smooth.digitLetters m (d i a)).map (encode i)) ∧
      ∀ i z, (2 : ℤ)^(r i) * n < |z| → digitsOf i z = [])
    (m k N b s : ℕ) (R x : ℝ)
    (hm : 0 < m) (hN : N = m^k) (hR : 1 ≤ R) (hx : 0 ≤ x)
    (hscale : x^3 ≤ R) (hs : s = Nat.log 2 ⌊(N : ℝ) / R^20⌋₊) :
    let r := fun i : Fin (b*s) × Bool => ((finProdFinEquiv (m := b) (n := s)).symm i.1).2.val
    let n := ⌊x^3/2⌋₊
    ∃ digits : Fin (b*s) × Bool → ℕ → Fin k → ℤ,
      (∀ i, (2 : ℤ)^(r i) * n < (m : ℤ)^k) ∧
      (∀ i, ∀ a ∈ Finset.range (2*n+1),
        (∀ p, (digits i a p).natAbs < m) ∧
        (∀ p q, (Q484.Smooth.digitFactor m (digits i a p) p q).natAbs ≤ m) ∧
        (2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a =
          ∑ p, ∏ q, Q484.Smooth.digitFactor m (digits i a p) p q) ∧
      ∀ (X : Type) (encode : Fin (b*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → X),
        ∃ word : Fin (b*s) × Bool → ℤ → List X,
          (∀ i z, ∀ q ∈ word i z, ∃ l, Q484.Smooth.boundedLetter m l ∧ encode i l = q) ∧
          (∀ i z, |z| ≤ (2 : ℤ)^(r i) * n → ∃ v : Fin k → ℤ,
            (∀ p q, (Q484.Smooth.digitFactor m (v p) p q).natAbs ≤ m) ∧
            z = (∑ p, ∏ q, Q484.Smooth.digitFactor m (v p) p q) ∧
            word i z = (Q484.Smooth.digitLetters m v).map (encode i)) ∧
          (∀ i, ∀ a ∈ Finset.range (2*n+1),
            word i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a) =
              (Q484.Smooth.digitLetters m (digits i a)).map (encode i) ∧
            (word i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)).length ≤ k * (3 * 2^k)) ∧
          ∀ i z, (2 : ℤ)^(r i) * n < |z| → word i z = [] := by
  intro r n
  obtain ⟨d, hsize, hd, hw⟩ := earlyN5StationWitness34 m k N b s R x hm hN hR hx hscale hs
  refine ⟨d, hsize, hd, ?_⟩
  intro X encode
  obtain ⟨word, hmem, hrep, hfreq, hout⟩ :=
    extend m k n hm r hsize d (fun i a ha => (hd i a ha).2) encode
  refine ⟨word, hmem, hrep, ?_, hout⟩
  intro i a ha
  refine ⟨hfreq i a ha, ?_⟩
  have h := hw X encode i a ha
  rw [hfreq i a ha, ← h.1]
  exact h.2

end Q484.Unnumbered20
