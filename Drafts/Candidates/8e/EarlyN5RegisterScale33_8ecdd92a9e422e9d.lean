import EarlyN5RegisterFrequency32
open Q484.Smooth

namespace Q484.Unnumbered20

theorem earlyN5RegisterScale33 (m k N b s l : ℕ) (R : ℝ)
    (hm : 0 < m) (hN : N = m^k) (hR : 1 ≤ R)
    (hs : s = Nat.log 2 ⌊(N : ℝ) / R^20⌋₊)
    (t : Fin l → Fin (b*s) × Bool) :
    let r := fun j : Fin l => ((finProdFinEquiv (m := b) (n := s)).symm (t j).1).2.val
    let n := ⌊R/2⌋₊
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
  let x := R ^ (1/3 : ℝ)
  have hp : 0 < R := zero_lt_one.trans_le hR
  have hx : 0 < x := Real.rpow_pos_of_pos hp _
  have hc : x^3 = R := by
    unfold x
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  have h := earlyN5RegisterFrequency32 m k N b s l R x hm hN hR hx.le hc.le hs t
  simpa only [hc] using h

end Q484.Unnumbered20
