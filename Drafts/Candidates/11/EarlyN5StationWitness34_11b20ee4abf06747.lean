import EarlyN5FrequencyWord25
import EarlyN5DigitScale25

namespace Q484.Unnumbered20

theorem earlyN5StationWitness34 (m k N b s : ℕ) (R x : ℝ)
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
        let digitsOf := fun (i : Fin (b*s) × Bool) (z : ℤ) =>
          (Q484.Smooth.digitLetters m (digits i (z / (2 : ℤ)^(r i) + n).toNat)).map (encode i)
        ∀ i, ∀ a ∈ Finset.range (2*n+1),
          digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a) =
            (Q484.Smooth.digitLetters m (digits i a)).map (encode i) ∧
          (digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)).length ≤ k * (3 * 2^k) := by
  intro r n
  let e := Fintype.equivFin (Fin (b*s) × Bool)
  obtain ⟨d, hd, hw⟩ := earlyN5FrequencyWord25 m k N b s _ R x hm hN hR hx hscale hs e.symm
  refine ⟨fun i => d (e i), ?_, ?_, ?_⟩
  · intro i
    exact earlyN5DigitScale25 m k N (r i) R x hN hR hx hscale
      (by rw [← hs]; exact ((finProdFinEquiv (m := b) (n := s)).symm i.1).2.isLt)
  · intro i a ha
    have h := hd (e i) a ha
    simp only [Equiv.symm_apply_apply] at h
    exact h
  · intro X encode digitsOf i a ha
    have h := hw X (fun j => encode (e.symm j)) (e i) a ha
    simp only [Equiv.symm_apply_apply] at h
    exact h

end Q484.Unnumbered20
