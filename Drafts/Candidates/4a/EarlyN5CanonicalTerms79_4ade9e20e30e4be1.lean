import Q484.Smooth.GridFromTerms
import Q484.Smooth.WaveTransfer
import Q484.Smooth.WeightedNorm
import Q484.Smooth.FourierTest

namespace Q484.Smooth
open scoped NumberField
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5CanonicalTerms79 {K I Ξ : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
    (σ : K →+* ℂ) (ii : K) (hii : σ ii = Complex.I) (bits : ℕ)
    (N s m H : ℕ) [Nonempty (sliceData H m N s)] (x : ℝ)
    (L : Matrix I (testGrid H m N) ℂ) (R : Matrix (testGrid H m N) I ℂ)
    (digits : Fin (m*s) × Bool → ℤ → List Ξ) (Z : Ξ → Matrix I I K)
    (E : Fin (m*s) × Bool → ℤ → Matrix I I ℂ)
    {δ B : ℝ} {U M P r T : ℕ} (hRL : R * L = 1)
    (hl : ∀ j k, ‖L j k‖ ≤ 2^M) (hr : ∀ j k, ‖R j k‖ ≤ 2^M)
    (he : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ i j, ‖E t u i j - σ (((digits t u).map Z).prod i j)‖ ≤ δ)
    (ha : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ i j, ‖σ (((digits t u).map Z).prod i j)‖ ≤ B)
    (hsmall : ((waveIndices x).card : ℝ) * (δ + (2 / (2 : ℝ)^bits) * B) ≤ 1 / 2^(P+1))
    (hsize : ((waveIndices x).card : ℝ) * (δ + B) ≤ 2^T)
    (hrd : r ≤ 2^U) (hbits : P+U+(2*U+2*M+T+1)+4 ≤ bits)
    (hd : Fintype.card I ≤ 2^(U/2)) (hn : m*s+1 ≤ U)
    (hu : 1024 ≤ U) (hm : U^400 ≤ 2*U+2*M+1) (hp : (2*U+2*M+1)*U^3 ≤ P)
    (hx : 0 ≤ x) (hx' : (U:ℝ)^1203 ≤ x^3) :
    let n := ⌊x^3/2⌋₊
    let u := fun (t : Fin (m*s) × Bool) a => (2 : ℤ)^(waveBit t) * kernelFreq n a
    let w := fun (t : Fin (m*s) × Bool) a => bitWeight centeredLength n a (cosineMass n) t.2
    (∀ t, (L * Matrix.diagonal (gridValue N s m H x t) * R -
      ∑ a ∈ waveIndices x, w t a • E t (u t a)).rank ≤ r) →
    ∃ v : Fin (m*s) × Bool → ℕ → K,
      (∀ t a, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (v t a)) ∧
      (∀ t a (τ : K →+* ℂ), ‖τ (v t a)‖ ≤ 1 + 2 / (2 : ℝ)^bits) ∧
    ∃ C : Fin (m*s) × Bool → Matrix I I K,
    ∃ out : Matrix (sliceEndpoint H m N s) I K, ∃ input : Matrix I (sliceEndpoint H m N s) K,
      (∀ t (τ : K →+* ℂ), ((C t).map τ).rank ≤ r) ∧
      (∀ t j k, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)})^2) (C t j k)) ∧
      (∀ j k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (out j k)) ∧
      (∀ j k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (input j k)) ∧
      (∀ t (τ : K →+* ℂ) j k, ‖τ (C t j k)‖ ≤ (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
        (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits)) ∧
      (∀ τ : K →+* ℂ, ∀ j k, ‖τ (out j k)‖ ≤ 2^M + 2 / (2 : ℝ)^bits) ∧
      (∀ τ : K →+* ℂ, ∀ j k, ‖τ (input j k)‖ ≤ 2^M + 2 / (2 : ℝ)^bits) ∧
      Real.sqrt (∑ a, ‖σ (sliceK ((fun t => ∑ j ∈ waveIndices x,
        v t j • ((digits t (u t j)).map Z).prod) + C) word out input a) - exactTest N s m H a‖^2) ≤
        1 / (2 : ℝ)^(U^400) * Real.sqrt (∑ a, ‖exactTest N s m H a‖^2) := by
  intro n u w hrank
  have hw (t : Fin (m*s) × Bool) (a : ℕ) : ‖w t a‖ ≤ 1 :=
    cosineBitWeight_norm n a t.2
  have window (t : Fin (m*s) × Bool) (a : ℕ) (ha' : a ∈ waveIndices x) :
      |u t a| ≤ (2 : ℤ)^(waveBit t) * n :=
    kernelFreq_scaled_le n a (waveBit t) ha'
  refine grid_from_terms σ ii hii bits N s m H x L R (waveIndices x) w
    (fun t a => E t (u t a)) (fun t a => ((digits t (u t a)).map Z).prod)
    hRL hl hr hw (fun t a h => he t _ (window t a h))
    (fun t a h => ha t _ (window t a h)) hsmall hrank ?_ hrd hbits hd hn hu hm hp hx hx'
  intro t i j
  exact (weighted_entry_norm (waveIndices x) (w t) (fun a => E t (u t a))
    (fun a => (((digits t (u t a)).map Z).prod).map σ) (fun a _ => hw t a)
    (fun a h => he t _ (window t a h)) (fun a h => ha t _ (window t a h)) i j).trans hsize

end Q484.Smooth
