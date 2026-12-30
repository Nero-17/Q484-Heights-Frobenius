import EarlyN5SampledBranches94
import EarlyN5UniformCost95
namespace Q484.Smooth
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
theorem earlyN5ComplexReadout97 {K I E Ξ Ω : Type} [Field K] [Fintype I] [DecidableEq I]
    [Fintype E] [DecidableEq E] {m k b s : ℕ} (σ : K →+* ℂ) (x : ℝ)
    (encode : Fin (b*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (digits : Fin (b*s) × Bool → ℤ → List Ξ) (Z : Bool → Ξ → Matrix I I ℂ)
    (v : Fin (b*s) × Bool → ℕ → K) (C : Fin (b*s) × Bool → Matrix I I K)
    (out : Matrix E I K) (input : Matrix I E K)
    (B size displacement sensitivity precision R Tprime : ℝ) (height bits U₀ T : ℕ)
    (hp : 0 ≤ precision) (hr : 0 < R) (hd1 : displacement ≤ 1)
    (hb₀ : 0 ≤ B) (hs : 1 ≤ size) (hd : 0 ≤ displacement) (hc₀ : 0 ≤ sensitivity)
    (hbase : ∀ t l, boundedLetter m l → ∀ i j, ‖Z false (encode t l) i j‖ ≤ B)
    (letters : Fin (b*s) × Bool → (Fin k → ℤ) → List Ω)
    (old : Ω → Matrix I I ℂ) (changed : Ω → Matrix I I ℂ)
    (hexpand : ∀ t (v : Fin k → ℤ), (∀ i, (v i).natAbs ≤ m) →
      (letters t v).length = k ∧
      Z false (encode t (.inl v)) = ((letters t v).map old).prod ∧
      (Z true (encode t (.inl v))) = ((letters t v).map changed).prod)
    (hlocal : ∀ t (v : Fin k → ℤ), (∀ i, (v i).natAbs ≤ m) → ∀ l ∈ letters t v, ∀ i j,
      entryApprox size ((2:ℝ)^(-(precision * R^Tprime))) (old l i j) (changed l i j))
    (ideal : Bool → Fin (b*s) × Bool → Finset (Fin k) → Matrix I I ℂ)
    (hchange : ∀ t a, (Z true (encode t (.inr a))) =
      (Z false (encode t (.inr a))) + ideal true t a - ideal false t a)
    (hideal : ∀ t a i j, ‖ideal true t a i j - ideal false t a i j‖ ≤
      sensitivity * displacement)
    (hrep : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → ∃ v : Fin k → ℤ,
      (∀ p q, (digitFactor m (v p) p q).natAbs ≤ m) ∧
      u = (∑ p, ∏ q, digitFactor m (v p) p q) ∧
      digits t u = (digitLetters m v).map (encode t))

    (hb : 1 ≤ bits)
    (hv : ∀ t a (τ : K →+* ℂ), ‖τ (v t a)‖ ≤ 1 + 2 / (2 : ℝ)^bits)
    (hc : ∀ i b', ‖(C (i,b')).map σ‖ ≤ (2 : ℝ)^(U₀/2+((2*U₀+2*height+T+1)+1)))
    (ho : ∀ τ : K →+* ℂ, ∀ i j, ‖τ (out i j)‖ ≤ (2 : ℝ)^height + 2 / 2^bits)
    (hi : ∀ τ : K →+* ℂ, ∀ i j, ‖τ (input i j)‖ ≤ (2 : ℝ)^height + 2 / 2^bits) :
    let L := max ((Fintype.card I : ℝ)^k * (k+1 : ℕ) * size^k) sensitivity
    let cap := (2 : ℝ)^(U₀/2+((2*U₀+2*height+T+1)+1))
    let M := max 1 (max cap ((Fintype.card I : ℝ) * (B + L * 2)))
    let loss := (Fintype.card I : ℝ) * L
    let n := ⌊x^3/2⌋₊
    let length := max 1 (k*(3*2^k))
    let A := fun c (t : Fin (b*s) × Bool) => ∑ a ∈ waveIndices x,
      σ (v t a) • ((digits t ((2 : ℤ)^(waveBit t) * kernelFreq n a)).map (Z c)).prod
    Real.sqrt (∑ a, ‖sliceK (A false + fun t => (C t).map σ) word (out.map σ) (input.map σ) a -
      sliceK (A true + fun t => (C t).map σ) word (out.map σ) (input.map σ) a‖ ^ 2) ≤
      Real.sqrt (↑(2^(b*s) * (Fintype.card E * Fintype.card E) : ℕ) : ℝ) *
        ((↑((2*n+1+1)^(b*s) : ℕ) : ℝ) * ((Fintype.card E : ℝ) * Fintype.card I * ((2 : ℝ)^height + 2 / 2^bits)^2 *
          ((((b*s : ℕ) : ℝ)*(2*M^length)^(b*s)*(2*((length : ℝ)*M^length*loss)))*(displacement + (2:ℝ)^(-(precision * R^Tprime)))))) := by
  exact earlyN5UniformCost95 earlyN5SampledBranches94 (m := m) (b := b) (s := s)
    (RingHom.id ℂ) x encode digits Z (fun t a => σ (v t a)) (fun t => (C t).map σ)
    (out.map σ) (input.map σ) B size displacement sensitivity precision R Tprime height bits U₀ T
    hp hr hd1 hb₀ hs hd hc₀ hbase letters old changed hexpand hlocal ideal hchange hideal hrep hb
    (fun t a τ => hv t a (τ.comp σ)) hc (fun τ => ho (τ.comp σ)) (fun τ => hi (τ.comp σ))
end Q484.Smooth
