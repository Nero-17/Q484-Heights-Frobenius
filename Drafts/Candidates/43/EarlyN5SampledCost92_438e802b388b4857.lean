import EarlyN5SupportedFrob84
import EarlyN5RectEndpoints88
namespace Q484.Smooth
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem earlyN5SampledCost92 {K I E Ξ : Type} [Field K] [Fintype I] [DecidableEq I]
    [Fintype E] [DecidableEq E] {m k b s : ℕ} (σ : K →+* ℂ) (x : ℝ)
    (encode : Fin (b*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (digits : Fin (b*s) × Bool → ℤ → List Ξ) (Z : Bool → Ξ → Matrix I I K)
    (v : Fin (b*s) × Bool → ℕ → K) (C : Fin (b*s) × Bool → Matrix I I K)
    (out : Matrix E I K) (input : Matrix I E K)
    (M loss : ℝ) (height bits U₀ T : ℕ) (displacement precision R Tprime : ℝ) (hm : 1 ≤ M) (hl : 0 ≤ loss) (he : 0 ≤ displacement)
    (hu : ∀ c t l, boundedLetter m l → ‖(Z c (encode t l)).map σ‖ ≤ M)
    (hd : ∀ t l, boundedLetter m l →
      ‖(Z false (encode t l)).map σ - (Z true (encode t l)).map σ‖ ≤ loss * (displacement + (2:ℝ)^(-(precision * R^Tprime))))
    (hrep : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → ∃ v : Fin k → ℤ,
      (∀ p q, (digitFactor m (v p) p q).natAbs ≤ m) ∧
      u = (∑ p, ∏ q, digitFactor m (v p) p q) ∧
      digits t u = (digitLetters m v).map (encode t))

    (hb : 1 ≤ bits)
    (hv : ∀ t a (τ : K →+* ℂ), ‖τ (v t a)‖ ≤ 1 + 2 / (2 : ℝ)^bits)
    (hc : ∀ i b', ‖(C (i,b')).map σ‖ ≤ (2 : ℝ)^(U₀/2+((2*U₀+2*height+T+1)+1)))
    (hcap : (2 : ℝ)^(U₀/2+((2*U₀+2*height+T+1)+1)) ≤ M)
    (ho : ∀ τ : K →+* ℂ, ∀ i j, ‖τ (out i j)‖ ≤ (2 : ℝ)^height + 2 / 2^bits)
    (hi : ∀ τ : K →+* ℂ, ∀ i j, ‖τ (input i j)‖ ≤ (2 : ℝ)^height + 2 / 2^bits) :
    let n := ⌊x^3/2⌋₊
    let length := max 1 (k*(3*2^k))
    let A := fun c (t : Fin (b*s) × Bool) => ∑ a ∈ waveIndices x,
      v t a • ((digits t ((2 : ℤ)^(waveBit t) * kernelFreq n a)).map (Z c)).prod
    Real.sqrt (∑ a, ‖σ (sliceK (A false + C) word out input a) -
      σ (sliceK (A true + C) word out input a)‖ ^ 2) ≤
      Real.sqrt (↑(2^(b*s) * (Fintype.card E * Fintype.card E) : ℕ) : ℝ) *
        ((↑((2*n+1+1)^(b*s) : ℕ) : ℝ) * ((Fintype.card E : ℝ) * Fintype.card I * ((2 : ℝ)^height + 2 / 2^bits)^2 *
          ((((b*s : ℕ) : ℝ)*(2*M^length)^(b*s)*(2*((length : ℝ)*M^length*loss)))*(displacement + (2:ℝ)^(-(precision * R^Tprime)))))) := by
  intro n length A
  have hb' : (2 : ℝ) ≤ 2^bits := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb)
  have hw : ∀ t a, a ∈ waveIndices x → ‖σ (v t a)‖ ≤ 2 := by
    intro t a _
    refine (hv t a σ).trans ?_
    have h := (div_le_one (by positivity : (0:ℝ) < 2^bits)).mpr hb'
    linarith only [h]
  have herr : 0 ≤ displacement + (2:ℝ)^(-(precision * R^Tprime)) := by positivity
  refine (earlyN5SupportedFrob84 (m := m) (b := b) (s := s) σ x encode digits Z v C out input
    M loss _ hm hl herr hu hd hrep (fun t => (hc t.1 t.2).trans hcap) hw).trans ?_
  exact Q484.Compression.earlyN5RectEndpoints88 σ out input height bits b s ho hi
    (↑((2*n+1+1)^(b*s) : ℕ) : ℝ)
    ((((b*s : ℕ) : ℝ)*(2*M^length)^(b*s)*(2*((length : ℝ)*M^length*loss)))*
      (displacement + (2:ℝ)^(-(precision * R^Tprime)))) (by positivity) (by positivity)

end Q484.Smooth
