import Q484.Smooth.WordLocal
import Q484.Smooth.WordApprox
import Q484.Smooth.WaveTransfer

namespace Q484.Smooth
set_option maxHeartbeats 2500000
theorem earlyN5WindowEntry80 {K I Ξ : Type} [Field K] [Fintype I] [DecidableEq I]
    {m k b s : ℕ} (x : ℝ) (σ : K →+* ℂ) (Z : Ξ → Matrix I I K)
    (encode : Fin (b*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (digits : Fin (b*s) × Bool → ℤ → List Ξ) (B : ℝ) (hB : 1 ≤ B)
    (hz : ∀ t l, boundedLetter m l → ∀ i j, ‖σ (Z (encode t l) i j)‖ ≤ B)
    (hrep : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → ∃ v : Fin k → ℤ,
      (∀ p q, (digitFactor m (v p) p q).natAbs ≤ m) ∧
      u = (∑ p, ∏ q, digitFactor m (v p) p q) ∧
      digits t u = (digitLetters m v).map (encode t)) :
    ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ i j, ‖σ (((digits t u).map Z).prod i j)‖ ≤
        ((Fintype.card I : ℝ) * B + 1)^(k * (3 * 2^k)) := by
  intro t u hu i j
  obtain ⟨v, hv, _, hw⟩ := hrep t u hu
  have hl : (digits t u).length = k * (3 * 2^k) := by
    rw [hw, List.length_map, digitLetters_length]
  have bound : ∀ l ∈ digits t u, ∀ a b,
      entryApprox B 0 (σ (Z l a b)) ((Z l).map σ a b) := by
    intro l h a b
    rw [hw] at h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    have hq' := hz t q (digitLetters_bounded v hv q hq) a b
    exact ⟨hq', hq', by simp⟩
  rw [← hl]
  exact (wordApprox σ Z (fun l => (Z l).map σ) (digits t u) hB le_rfl bound i j).1
end Q484.Smooth
