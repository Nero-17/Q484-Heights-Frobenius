import EarlyN5CanonicalFrob81
import EarlyN5SampleSupport82

namespace Q484.Smooth
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem earlyN5SupportedFrob84 {K I E Ξ : Type} [Field K] [Fintype I] [DecidableEq I]
    [Fintype E] [DecidableEq E] {m k b s : ℕ} (σ : K →+* ℂ) (x : ℝ)
    (encode : Fin (b*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (digits : Fin (b*s) × Bool → ℤ → List Ξ) (Z : Bool → Ξ → Matrix I I K)
    (v : Fin (b*s) × Bool → ℕ → K) (C : Fin (b*s) × Bool → Matrix I I K)
    (out : Matrix E I K) (input : Matrix I E K)
    (M loss error : ℝ) (hm : 1 ≤ M) (hl : 0 ≤ loss) (he : 0 ≤ error)
    (hu : ∀ c t l, boundedLetter m l → ‖(Z c (encode t l)).map σ‖ ≤ M)
    (hd : ∀ t l, boundedLetter m l →
      ‖(Z false (encode t l)).map σ - (Z true (encode t l)).map σ‖ ≤ loss * error)
    (hrep : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → ∃ v : Fin k → ℤ,
      (∀ p q, (digitFactor m (v p) p q).natAbs ≤ m) ∧
      u = (∑ p, ∏ q, digitFactor m (v p) p q) ∧
      digits t u = (digitLetters m v).map (encode t))
    (hc : ∀ t, ‖(C t).map σ‖ ≤ M)
    (hw : ∀ t a, a ∈ waveIndices x → ‖σ (v t a)‖ ≤ 2) :
    let n := ⌊x^3/2⌋₊
    let length := max 1 (k*(3*2^k))
    let A := fun c (t : Fin (b*s) × Bool) => ∑ a ∈ waveIndices x,
      v t a • ((digits t ((2 : ℤ)^(waveBit t) * kernelFreq n a)).map (Z c)).prod
    Real.sqrt (∑ a, ‖σ (sliceK (A false + C) word out input a) -
      σ (sliceK (A true + C) word out input a)‖ ^ 2) ≤
      Real.sqrt (↑(2^(b*s) * (Fintype.card E * Fintype.card E) : ℕ) : ℝ) *
        ((↑((2*n+1+1)^(b*s) : ℕ) : ℝ) * (‖out.map σ‖ *
          ((((b*s : ℕ) : ℝ)*(2*M^length)^(b*s)*(2*((length : ℝ)*M^length*loss)))*error) * ‖input.map σ‖)) := by
  intro n length A
  obtain ⟨Y,hy,hdiff,hwords⟩ := earlyN5SampleSupport82 (m := m) (b := b) (s := s)
    x σ Z encode digits M loss error (zero_le_one.trans hm) hl he hu hd hrep
  let B := fun c (t : Fin (b*s) × Bool) => ∑ a ∈ waveIndices x,
    v t a • ((digits t ((2 : ℤ)^(waveBit t) * kernelFreq n a)).map (Y c)).prod
  have same : B = A := by
    funext c t
    apply Finset.sum_congr rfl
    intro a ha
    exact congrArg (fun T : Matrix I I K => v t a • T) ((hwords t a ha).2 c)
  rw [← same]
  exact earlyN5CanonicalFrob81 (m := b) (s := s) σ x digits Y v C out input
    length M loss error (le_max_left _ _) hm hl he
    (fun t a ha => (hwords t a ha).1.le.trans (le_max_right _ _)) hy hdiff hc hw

end Q484.Smooth
