import EarlyN5SampledCost92
namespace Q484.Smooth
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem earlyN5MappedRemainder152 {K I E Ξ : Type} [Field K] [Fintype I] [DecidableEq I]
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
    (hi : ∀ τ : K →+* ℂ, ∀ i j, ‖τ (input i j)‖ ≤ (2 : ℝ)^height + 2 / 2^bits)
    (goal : (Fin (b*s) → Bool) → Matrix E E ℂ) :
    let n := ⌊x^3/2⌋₊
    let length := max 1 (k*(3*2^k))
    let A := fun c (t : Fin (b*s) × Bool) => ∑ a ∈ waveIndices x,
      v t a • ((digits t ((2 : ℤ)^(waveBit t) * kernelFreq n a)).map (Z c)).prod
    let read := fun c (z : Fin (b*s) → Bool) => Matrix.of fun i j =>
      sliceK (fun t => (A c t).map σ + (C t).map σ) word (out.map σ) (input.map σ) (z,i,j)
    let remainder := fun a : (Fin (b*s) → Bool) × E × E =>
      read false a.1 a.2.1 a.2.2 - read true a.1 a.2.1 a.2.2
    (∀ z i j, read false z i j - goal z i j =
      (read true z - goal z) i j + remainder (z,i,j)) ∧
    Real.sqrt (∑ a, ‖remainder a‖ ^ 2) ≤
      Real.sqrt (↑(2^(b*s) * (Fintype.card E * Fintype.card E) : ℕ) : ℝ) *
        ((↑((2*n+1+1)^(b*s) : ℕ) : ℝ) * ((Fintype.card E : ℝ) * Fintype.card I * ((2 : ℝ)^height + 2 / 2^bits)^2 *
          ((((b*s : ℕ) : ℝ)*(2*M^length)^(b*s)*(2*((length : ℝ)*M^length*loss)))*(displacement + (2:ℝ)^(-(precision * R^Tprime)))))) := by
  intro n length A read remainder
  constructor
  · intro z i j
    change read false z i j - goal z i j =
      (read true z i j - goal z i j) + (read false z i j - read true z i j)
    abel
  · have bound := earlyN5SampledCost92 (m := m) (b := b) (s := s) σ x encode digits Z v C
      out input M loss height bits U₀ T displacement precision R Tprime hm hl he hu hd hrep hb hv hc hcap ho hi
    dsimp only at bound
    simp only [sliceK_map_add] at bound
    exact bound

end Q484.Smooth
