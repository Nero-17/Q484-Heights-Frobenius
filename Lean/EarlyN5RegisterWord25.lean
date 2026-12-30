import EarlyN5DigitScale25
import EarlyN5DigitTable25

namespace Q484.Unnumbered20

theorem earlyN5RegisterWord25 (m k N b s l : ℕ) (R x : ℝ)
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
        ∀ j, ∀ a ∈ Finset.range (2*n+1),
          ((Q484.Smooth.digitLetters m (digits j a)).map (encode j)).length ≤ k * (3 * 2^k) := by
  intro r n
  have table (j : Fin l) :=
    earlyN5DigitTable25 m k (r j) x hm
      (earlyN5DigitScale25 m k N (r j) R x hN hR hx hscale
        (by rw [← hs]; exact ((finProdFinEquiv (m := b) (n := s)).symm (t j).1).2.isLt))
  refine ⟨fun j => (table j).choose, ?_, ?_⟩
  · intro j a ha
    obtain ⟨hd, hf, he, _⟩ := (table j).choose_spec a ha
    exact ⟨hd, hf, he⟩
  · intro X encode j a ha
    rw [List.length_map]
    exact ((table j).choose_spec a ha).2.2.2.le

end Q484.Unnumbered20
