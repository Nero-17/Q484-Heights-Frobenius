import EarlyN5RegisterWord25
import Q484.Smooth.LabelFixed
open Q484.Smooth

namespace Q484.Unnumbered20

theorem earlyN5RegisterRank31 (m k N b s l : ℕ) (R x : ℝ)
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
      (∀ (X : Type) (encode : Fin l → ((Fin k → ℤ) ⊕ Finset (Fin k)) → X),
        ∀ j, ∀ a ∈ Finset.range (2*n+1),
          ((Q484.Smooth.digitLetters m (digits j a)).map (encode j)).length ≤ k * (3 * 2^k)) ∧
      ∀ [instN : NeZero N] {V Y : Type} [AddCommGroup V] [Module ℂ V]
        [Fintype Y] [DecidableEq Y] (S : Finset (Finset (Fin k))) (q : ↥S → V)
        (h : Finset.univ ∈ S) (T : V → Matrix Y Y ℂ)
        (_ht : T 0 = 1) (_ha : ∀ a b, T (a+b) = T a * T b),
        ∀ j, ∀ a ∈ Finset.range (2*n+1),
          (((digitLetters m (digits j a)).map (selectionAlphabet N S q T)).prod -
            digitAction N k (q ⟨Finset.univ,h⟩) T ((2 : ℤ)^(r j) * ((a : ℤ) - n))).rank * N ≤
            k * (Fintype.card (Y × (Fin k → Fin N)) * (2^k * (k*m))) := by
  intro r n
  obtain ⟨digits, hd, hb⟩ := earlyN5RegisterWord25 m k N b s l R x hm hN hR hx hscale hs t
  refine ⟨digits, hd, hb, ?_⟩
  intro instN V Y instV instM instY instD S q h T ht ha j a ha'
  exact selectionFixed (N := N) (m := m) S q h T ht ha _ (digits j a)
    (hd j a ha').2.1 (hd j a ha').2.2

end Q484.Unnumbered20
