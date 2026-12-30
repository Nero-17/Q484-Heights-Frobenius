import Q484.Smooth.WordLocal
import Q484.Smooth.WordApprox
import Q484.Smooth.WaveTransfer

namespace Q484.Smooth
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 4000000

theorem earlyN5SampleSupport82 {K I Ξ : Type} [Field K] [Fintype I] [DecidableEq I]
    {m k b s : ℕ} (x : ℝ) (σ : K →+* ℂ) (Z : Bool → Ξ → Matrix I I K)
    (encode : Fin (b*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (digits : Fin (b*s) × Bool → ℤ → List Ξ) (M loss error : ℝ)
    (hm : 0 ≤ M) (hl : 0 ≤ loss) (he : 0 ≤ error)
    (hu : ∀ c t l, boundedLetter m l → ‖(Z c (encode t l)).map σ‖ ≤ M)
    (hd : ∀ t l, boundedLetter m l →
      ‖(Z false (encode t l)).map σ - (Z true (encode t l)).map σ‖ ≤ loss * error)
    (hrep : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → ∃ v : Fin k → ℤ,
      (∀ p q, (digitFactor m (v p) p q).natAbs ≤ m) ∧
      u = (∑ p, ∏ q, digitFactor m (v p) p q) ∧
      digits t u = (digitLetters m v).map (encode t)) :
    let u := fun (t : Fin (b*s) × Bool) a => (2 : ℤ)^(waveBit t) * kernelFreq ⌊x^3/2⌋₊ a
    ∃ Y : Bool → Ξ → Matrix I I K,
      (∀ c l, ‖(Y c l).map σ‖ ≤ M) ∧
      (∀ l, ‖(Y false l).map σ - (Y true l).map σ‖ ≤ loss * error) ∧
      ∀ t a, a ∈ waveIndices x →
        (digits t (u t a)).length = k * (3 * 2^k) ∧
        ∀ c, ((digits t (u t a)).map (Y c)).prod = ((digits t (u t a)).map (Z c)).prod := by
  classical
  intro u
  let used := fun l : Ξ => ∃ t q, boundedLetter m q ∧ encode t q = l
  let Y := fun c l => if used l then Z c l else 0
  have hz : (0 : Matrix I I K).map σ = 0 := by ext; simp
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro c l
    by_cases h : used l
    · simp only [Y, if_pos h]
      obtain ⟨t,q,hq,rfl⟩ := h
      exact hu c t q hq
    · simpa only [Y, if_neg h, hz, norm_zero] using hm
  · intro l
    by_cases h : used l
    · simp only [Y, if_pos h]
      obtain ⟨t,q,hq,rfl⟩ := h
      exact hd t q hq
    · simpa only [Y, if_neg h, sub_self, norm_zero] using mul_nonneg hl he
  · intro t a ha
    have hwin : |u t a| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ :=
      kernelFreq_scaled_le ⌊x^3/2⌋₊ a (waveBit t) ha
    obtain ⟨v,hv,_,hw⟩ := hrep t (u t a) hwin
    rw [hw, List.length_map, digitLetters_length]
    refine ⟨rfl, ?_⟩
    intro c
    apply congrArg List.prod
    apply List.map_congr_left
    intro l hl'
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hl'
    exact if_pos (show used (encode t q) from ⟨t,q,digitLetters_bounded v hv q hq,rfl⟩)

end Q484.Smooth
