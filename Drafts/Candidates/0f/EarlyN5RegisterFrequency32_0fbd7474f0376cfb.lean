import EarlyN5RegisterRank31
import EarlyN5FrequencyBijection30
import EarlyN5ShiftBound30

open Q484.Smooth

namespace Q484.Unnumbered20

theorem earlyN5RegisterFrequency32 (m k N b s l : ℕ) (R x : ℝ)
    (hm : 0 < m) (hN : N = m^k) (hR : 1 ≤ R) (hx : 0 ≤ x)
    (hscale : x^3 ≤ R) (hs : s = Nat.log 2 ⌊(N : ℝ) / R^20⌋₊)
    (t : Fin l → Fin (b*s) × Bool) :
    let r := fun j : Fin l => ((finProdFinEquiv (m := b) (n := s)).symm (t j).1).2.val
    let n := ⌊x^3/2⌋₊
    ∃ digits : Fin l → ℕ → Fin k → ℤ,
      ∀ j : Fin l, ∀ z : ℤ, -(n : ℤ) ≤ z → z ≤ n →
        let a := (z + n).toNat
        a ∈ Finset.range (2*n+1) ∧ (a : ℤ) - n = z ∧
        4 * |(2 : ℝ)^(r j) * (z : ℝ)| * R^19 ≤ N ∧
        (2 : ℤ)^(r j) * z = ∑ p, ∏ q, digitFactor m (digits j a p) p q ∧
        (∀ (X : Type) (encode : Fin l → ((Fin k → ℤ) ⊕ Finset (Fin k)) → X),
          ((digitLetters m (digits j a)).map (encode j)).length ≤ k * (3 * 2^k)) ∧
        ∀ [instN : NeZero N] {V Y : Type} [AddCommGroup V] [Module ℂ V]
          [Fintype Y] [DecidableEq Y] (S : Finset (Finset (Fin k))) (q : ↥S → V)
          (h : Finset.univ ∈ S) (T : V → Matrix Y Y ℂ)
          (_ht : T 0 = 1) (_ha : ∀ u v, T (u+v) = T u * T v),
          (((digitLetters m (digits j a)).map (selectionAlphabet N S q T)).prod -
            digitAction N k (q ⟨Finset.univ,h⟩) T ((2 : ℤ)^(r j) * z)).rank * N ≤
            k * (Fintype.card (Y × (Fin k → Fin N)) * (2^k * (k*m))) := by
  intro r n
  obtain ⟨digits, hd, hb, hrank⟩ :=
    earlyN5RegisterRank31 m k N b s l R x hm hN hR hx hscale hs t
  refine ⟨digits, ?_⟩
  intro j z hlo hhi a
  obtain ⟨i, ⟨hi, he⟩, _⟩ := (earlyN5FrequencyBijection30 n).2.1 z hlo hhi
  have hia : i = a := by unfold a; omega
  rw [hia] at hi he
  refine ⟨hi, he, ?_, ?_, ?_, ?_⟩
  · have hn : 2 * (n : ℝ) ≤ R := by
      have hf : (n : ℝ) ≤ x^3/2 := Nat.floor_le (by positivity : 0 ≤ x^3/2)
      linarith
    have hr : r j < s := ((finProdFinEquiv (m := b) (n := s)).symm (t j).1).2.isLt
    have hz : (a : ℝ) - n = (z : ℝ) := by exact_mod_cast he
    rw [← hz]
    exact (earlyN5ShiftBound30 N s n R hR hn hs).2 (r j) hr a hi
  · have hw := (hd j a hi).2.2
    rw [he] at hw
    exact hw
  · intro X encode
    exact hb X encode j a hi
  · intro instN V Y instV instM instY instD S q h T ht ha
    have hw := hrank S q h T ht ha j a hi
    rw [he] at hw
    exact hw

end Q484.Unnumbered20
