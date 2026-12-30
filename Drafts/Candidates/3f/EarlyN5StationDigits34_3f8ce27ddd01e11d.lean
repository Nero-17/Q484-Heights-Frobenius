import EarlyN5FrequencyWord25

namespace Q484.Unnumbered20
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5StationDigits34 (m k N b s l : ℕ) (R x : ℝ)
    (hm : 0 < m) (hN : N = m^k) (hR : 1 ≤ R) (hx : 0 ≤ x)
    (hscale : x^3 ≤ R) (hs : s = Nat.log 2 ⌊(N : ℝ) / R^20⌋₊)
    (t : Fin l → Fin (b*s) × Bool) :
    let r := fun j : Fin l => ((finProdFinEquiv (m := b) (n := s)).symm (t j).1).2.val
    let n := ⌊x^3/2⌋₊
    ∃ digits : Fin (b*s) × Bool → ℕ → Fin k → ℤ,
      ∀ (X : Type) (encode : Fin (b*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → X),
        let digitsOf := fun (i : Fin (b*s) × Bool) (z : ℤ) =>
          (Q484.Smooth.digitLetters m (digits i
            (z / (2 : ℤ)^(((finProdFinEquiv (m := b) (n := s)).symm i.1).2.val) + n).toNat)).map (encode i)
        ∀ j : Fin l, ∀ a ∈ Finset.range (2*n+1),
          digitsOf (t j) ((2 : ℤ)^(r j) * Q484.Smooth.kernelFreq n a) =
            (Q484.Smooth.digitLetters m (digits (t j) a)).map (encode (t j)) ∧
          (digitsOf (t j) ((2 : ℤ)^(r j) * Q484.Smooth.kernelFreq n a)).length ≤ k * (3 * 2^k) ∧
          (2 : ℤ)^(r j) * ((a : ℤ) - n) =
            ∑ p, ∏ q, Q484.Smooth.digitFactor m (digits (t j) a p) p q := by
  intro r n
  let e := Fintype.equivFin (Fin (b*s) × Bool)
  obtain ⟨d, hd, hw⟩ := earlyN5FrequencyWord25 m k N b s _ R x hm hN hR hx hscale hs e.symm
  refine ⟨fun i => d (e i), ?_⟩
  intro X encode digitsOf j a ha
  have he := hw X (fun i => encode (e.symm i)) (e (t j)) a ha
  have ht := (hd (e (t j)) a ha).2.2
  simp only [Equiv.symm_apply_apply] at he ht
  exact ⟨he.1, he.2, ht⟩

end Q484.Unnumbered20
