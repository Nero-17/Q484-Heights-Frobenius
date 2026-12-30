import Q484.Smooth.WordLocal
import Q484.Smooth.WordApprox
import Q484.Smooth.WaveTransfer

namespace Q484.Smooth
set_option maxHeartbeats 3000000

theorem earlyN5WindowApprox83 {K I Ξ : Type} [Field K] [Fintype I] [DecidableEq I]
    {m k b s : ℕ} (x : ℝ) (σ : K →+* ℂ) (Z : Ξ → Matrix I I K)
    (V : Ξ → Matrix I I ℂ) (E : Fin (b*s) × Bool → ℤ → Matrix I I ℂ)
    (encode : Fin (b*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (digits : Fin (b*s) × Bool → ℤ → List Ξ) (B ε : ℝ) (hB : 1 ≤ B) (hε : 0 ≤ ε)
    (hz : ∀ t l, boundedLetter m l → ∀ i j,
      entryApprox B ε (σ (Z (encode t l) i j)) (V (encode t l) i j))
    (hrep : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → ∃ v : Fin k → ℤ,
      (∀ p q, (digitFactor m (v p) p q).natAbs ≤ m) ∧
      u = (∑ p, ∏ q, digitFactor m (v p) p q) ∧
      digits t u = (digitLetters m v).map (encode t))
    (hphysical : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      E t u = ((digits t u).map V).prod) :
    let d := k * (3 * 2^k)
    ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → ∀ i j,
      ‖E t u i j - σ (((digits t u).map Z).prod i j)‖ ≤
        (Fintype.card I : ℝ)^d * (d+1 : ℕ) * B^d * ε := by
  intro d t u hu i j
  obtain ⟨v,hv,_,hw⟩ := hrep t u hu
  have hlen : (digits t u).length = d := by
    rw [hw, List.length_map, digitLetters_length]
  have hletters : ∀ l ∈ digits t u, ∀ a c, entryApprox B ε (σ (Z l a c)) (V l a c) := by
    intro l hl
    rw [hw] at hl
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hl
    exact hz t q (digitLetters_bounded v hv q hq)
  have h := (wordApprox σ Z V (digits t u) hB hε hletters i j).2.2
  rw [hlen] at h
  rw [hphysical t u hu, norm_sub_rev]
  exact h

end Q484.Smooth
