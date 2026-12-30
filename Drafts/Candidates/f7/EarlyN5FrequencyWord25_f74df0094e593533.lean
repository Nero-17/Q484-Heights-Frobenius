import EarlyN5RegisterWord25

namespace Q484.Unnumbered20

theorem earlyN5FrequencyWord25 (m k N b s l : ℕ) (R x : ℝ)
    (hm : 0 < m) (hN : N = m^k) (hR : 1 ≤ R) (hx : 0 ≤ x)
    (hscale : x^3 ≤ R) (hs : s = Nat.log 2 ⌊(N : ℝ) / R^20⌋₊)
    (t : Fin l → Fin (b*s) × Bool) :
    let r := fun j : Fin l => ((finProdFinEquiv (m := b) (n := s)).symm (t j).1).2.val
    let n := ⌊x^3/2⌋₊
    ∃ digits : Fin l → ℕ → Fin k → ℤ,
      (∀ j, ∀ a ∈ Finset.range (2*n+1),
        (∀ p, (digits j a p).natAbs < m) ∧
        (∀ p q, (Q484.Smooth.digitFactor m (digits j a p) p q).natAbs ≤ m) ∧
        (2 : ℤ)^(r j) * ((a : ℤ) - n) =
          ∑ p, ∏ q, Q484.Smooth.digitFactor m (digits j a p) p q) ∧
      ∀ (X : Type) (encode : Fin l → ((Fin k → ℤ) ⊕ Finset (Fin k)) → X),
        let registerWord := fun (j : Fin l) (z : ℤ) =>
          (Q484.Smooth.digitLetters m (digits j (z / (2 : ℤ)^(r j) + n).toNat)).map (encode j)
        ∀ j, ∀ a ∈ Finset.range (2*n+1),
          registerWord j ((2 : ℤ)^(r j) * Q484.Smooth.kernelFreq n a) =
            (Q484.Smooth.digitLetters m (digits j a)).map (encode j) ∧
          (registerWord j ((2 : ℤ)^(r j) * Q484.Smooth.kernelFreq n a)).length ≤ k * (3 * 2^k) := by
  intro r n
  obtain ⟨digits, hd, hb⟩ := earlyN5RegisterWord25 m k N b s l R x hm hN hR hx hscale hs t
  refine ⟨digits, hd, ?_⟩
  intro X encode registerWord j a ha
  have inv : (((2 : ℤ)^(r j) * Q484.Smooth.kernelFreq n a) / (2 : ℤ)^(r j) + n).toNat = a := by
    rw [Int.mul_ediv_cancel_left _ (by positivity : (2 : ℤ)^(r j) ≠ 0)]
    simp [Q484.Smooth.kernelFreq]
  have eq : registerWord j ((2 : ℤ)^(r j) * Q484.Smooth.kernelFreq n a) =
      (Q484.Smooth.digitLetters m (digits j a)).map (encode j) := by
    unfold registerWord
    rw [inv]
  refine ⟨eq, ?_⟩
  rw [eq]
  exact hb X encode j a ha

end Q484.Unnumbered20
