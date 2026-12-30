import Q484.Smooth.WordLocal
import Q484.Smooth.Kernel
import Q484.Smooth.DigitWord

namespace Q484.Unnumbered20
open Q484.Smooth

theorem earlyN5ExtendDigits35 {I X : Type} (m k n : ℕ) (hm : 0 < m)
    (r : I → ℕ) (hs : ∀ i, (2 : ℤ)^(r i) * n < (m : ℤ)^k)
    (d : I → ℕ → Fin k → ℤ)
    (hd : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      (∀ j p, (digitFactor m (d i a j) j p).natAbs ≤ m) ∧
      (2 : ℤ)^(r i) * kernelFreq n a = ∑ j, ∏ p, digitFactor m (d i a j) j p)
    (encode : I → ((Fin k → ℤ) ⊕ Finset (Fin k)) → X) :
    ∃ digitsOf : I → ℤ → List X,
      (∀ i z, ∀ q ∈ digitsOf i z, ∃ l, boundedLetter m l ∧ encode i l = q) ∧
      (∀ i z, |z| ≤ (2 : ℤ)^(r i) * n → ∃ v : Fin k → ℤ,
        (∀ j p, (digitFactor m (v j) j p).natAbs ≤ m) ∧
        z = (∑ j, ∏ p, digitFactor m (v j) j p) ∧
        digitsOf i z = (digitLetters m v).map (encode i)) ∧
      (∀ i, ∀ a ∈ Finset.range (2*n+1),
        digitsOf i ((2 : ℤ)^(r i) * kernelFreq n a) =
          (digitLetters m (d i a)).map (encode i)) ∧
      ∀ i z, (2 : ℤ)^(r i) * n < |z| → digitsOf i z = [] := by
  classical
  let idx := fun (i : I) (z : ℤ) => (z / (2 : ℤ)^(r i) + n).toNat
  have step (i : I) (z : ℤ) (hz : |z| ≤ (2 : ℤ)^(r i) * n) :
      ∃ v : Fin k → ℤ, (∀ j p, (digitFactor m (v j) j p).natAbs ≤ m) ∧
        z = (∑ j, ∏ p, digitFactor m (v j) j p) ∧
        (∀ a ∈ Finset.range (2*n+1), z = (2 : ℤ)^(r i) * kernelFreq n a → v = d i a) := by
    have inv (a : ℕ) (he : z = (2 : ℤ)^(r i) * kernelFreq n a) : idx i z = a := by
      unfold idx
      rw [he, Int.mul_ediv_cancel_left _ (by positivity : (2 : ℤ)^(r i) ≠ 0)]
      simp [kernelFreq]
    by_cases h : ∃ a ∈ Finset.range (2*n+1), z = (2 : ℤ)^(r i) * kernelFreq n a
    · obtain ⟨a, ha, he⟩ := h
      refine ⟨d i a, (hd i a ha).1, he.trans (hd i a ha).2, ?_⟩
      intro b _ hb
      exact congrArg (d i) ((inv a he).symm.trans (inv b hb))
    · have hu := hz.trans_lt (hs i)
      rw [← Int.natCast_natAbs] at hu
      obtain ⟨v, _, hv, he⟩ := digitWord (k := k) hm z (by exact_mod_cast hu)
      exact ⟨v, hv, he, fun a ha he' => (h ⟨a, ha, he'⟩).elim⟩
  let words := fun (i : I) (z : ℤ) =>
    if hz : |z| ≤ (2 : ℤ)^(r i) * n then
      (digitLetters m (step i z hz).choose).map (encode i) else []
  refine ⟨words, ?_, ?_, ?_, ?_⟩
  · intro i z q hq
    unfold words at hq
    split at hq
    · rename_i hz
      obtain ⟨l, hl, he⟩ := List.mem_map.mp hq
      exact ⟨l, digitLetters_bounded _ (step i z hz).choose_spec.1 l hl, he⟩
    · simp at hq
  · intro i z hz
    exact ⟨(step i z hz).choose, (step i z hz).choose_spec.1,
      (step i z hz).choose_spec.2.1, dif_pos hz⟩
  · intro i a ha
    have hz := kernelFreq_scaled_le n a (r i) ha
    unfold words
    rw [dif_pos hz, (step i _ hz).choose_spec.2.2 a ha rfl]
  · intro i z hz
    unfold words
    exact dif_neg (not_le.mpr hz)

end Q484.Unnumbered20
