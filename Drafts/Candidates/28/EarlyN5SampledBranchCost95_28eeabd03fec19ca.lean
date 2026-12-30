import EarlyN5SampledCost92
import EarlyN5SampledLetters93
namespace Q484.Smooth
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem earlyN5SampledBranchCost95 (branches : ∀ {K I Ξ Ω : Type} [Field K] [Fintype I] [DecidableEq I]
    {m k b s : ℕ} (σ : K →+* ℂ)
    (encode : Fin (b*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (Z : Bool → Ξ → Matrix I I K)
    (B cap size displacement localization sensitivity : ℝ) (hb : 0 ≤ B)
    (hs : 1 ≤ size) (hd : 0 ≤ displacement) (he : 0 ≤ localization) (hc : 0 ≤ sensitivity)
    (hbase : ∀ t l, boundedLetter m l → ∀ i j, ‖σ (Z false (encode t l) i j)‖ ≤ B)
    (letters : Fin (b*s) × Bool → (Fin k → ℤ) → List Ω)
    (old : Ω → Matrix I I K) (changed : Ω → Matrix I I ℂ)
    (hexpand : ∀ t (v : Fin k → ℤ), (∀ i, (v i).natAbs ≤ m) →
      (letters t v).length = k ∧
      Z false (encode t (.inl v)) = ((letters t v).map old).prod ∧
      (Z true (encode t (.inl v))).map σ = ((letters t v).map changed).prod)
    (hlocal : ∀ t (v : Fin k → ℤ), (∀ i, (v i).natAbs ≤ m) → ∀ l ∈ letters t v, ∀ i j,
      entryApprox size localization (σ (old l i j)) (changed l i j))
    (ideal : Bool → Fin (b*s) × Bool → Finset (Fin k) → Matrix I I ℂ)
    (hchange : ∀ t a, (Z true (encode t (.inr a))).map σ =
      (Z false (encode t (.inr a))).map σ + ideal true t a - ideal false t a)
    (hideal : ∀ t a i j, ‖ideal true t a i j - ideal false t a i j‖ ≤
      sensitivity * displacement),
    let loss := max ((Fintype.card I : ℝ)^k * (k+1 : ℕ) * size^k) sensitivity
    let error := displacement + localization
    let M := max 1 (max cap ((Fintype.card I : ℝ) * (B + loss * error)))
    1 ≤ M ∧ cap ≤ M ∧
    (∀ c t l, boundedLetter m l → ‖(Z c (encode t l)).map σ‖ ≤ M) ∧
    ∀ t l, boundedLetter m l →
      ‖(Z false (encode t l)).map σ - (Z true (encode t l)).map σ‖ ≤
        ((Fintype.card I : ℝ) * loss) * error)
    {K I E Ξ Ω : Type} [Field K] [Fintype I] [DecidableEq I]
    [Fintype E] [DecidableEq E] {m k b s : ℕ} (σ : K →+* ℂ) (x : ℝ)
    (encode : Fin (b*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (digits : Fin (b*s) × Bool → ℤ → List Ξ) (Z : Bool → Ξ → Matrix I I K)
    (v : Fin (b*s) × Bool → ℕ → K) (C : Fin (b*s) × Bool → Matrix I I K)
    (out : Matrix E I K) (input : Matrix I E K)
    (B size displacement sensitivity precision R Tprime : ℝ) (height bits U₀ T : ℕ)
    (hb₀ : 0 ≤ B) (hs : 1 ≤ size) (hd₀ : 0 ≤ displacement) (hc₀ : 0 ≤ sensitivity)
    (hbase : ∀ t l, boundedLetter m l → ∀ i j, ‖σ (Z false (encode t l) i j)‖ ≤ B)
    (letters : Fin (b*s) × Bool → (Fin k → ℤ) → List Ω)
    (old : Ω → Matrix I I K) (changed : Ω → Matrix I I ℂ)
    (hexpand : ∀ t (v : Fin k → ℤ), (∀ i, (v i).natAbs ≤ m) →
      (letters t v).length = k ∧
      Z false (encode t (.inl v)) = ((letters t v).map old).prod ∧
      (Z true (encode t (.inl v))).map σ = ((letters t v).map changed).prod)
    (hlocal : ∀ t (v : Fin k → ℤ), (∀ i, (v i).natAbs ≤ m) → ∀ l ∈ letters t v, ∀ i j,
      entryApprox size ((2:ℝ)^(-(precision * R^Tprime))) (σ (old l i j)) (changed l i j))
    (ideal : Bool → Fin (b*s) × Bool → Finset (Fin k) → Matrix I I ℂ)
    (hchange : ∀ t a, (Z true (encode t (.inr a))).map σ =
      (Z false (encode t (.inr a))).map σ + ideal true t a - ideal false t a)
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
    let branchLoss := max ((Fintype.card I : ℝ)^k * (k+1 : ℕ) * size^k) sensitivity
    let loss := (Fintype.card I : ℝ) * branchLoss
    let cap := (2 : ℝ)^(U₀/2+((2*U₀+2*height+T+1)+1))
    let M := max 1 (max cap ((Fintype.card I : ℝ) *
      (B + branchLoss * (displacement + (2:ℝ)^(-(precision * R^Tprime))))))
    let n := ⌊x^3/2⌋₊
    let length := max 1 (k*(3*2^k))
    let A := fun c (t : Fin (b*s) × Bool) => ∑ a ∈ waveIndices x,
      v t a • ((digits t ((2 : ℤ)^(waveBit t) * kernelFreq n a)).map (Z c)).prod
    Real.sqrt (∑ a, ‖σ (sliceK (A false + C) word out input a) -
      σ (sliceK (A true + C) word out input a)‖ ^ 2) ≤
      Real.sqrt (↑(2^(b*s) * (Fintype.card E * Fintype.card E) : ℕ) : ℝ) *
        ((↑((2*n+1+1)^(b*s) : ℕ) : ℝ) * ((Fintype.card E : ℝ) * Fintype.card I * ((2 : ℝ)^height + 2 / 2^bits)^2 *
          ((((b*s : ℕ) : ℝ)*(2*M^length)^(b*s)*(2*((length : ℝ)*M^length*loss)))*(displacement + (2:ℝ)^(-(precision * R^Tprime)))))) := by
  intro branchLoss loss cap M
  have hl : 0 ≤ branchLoss := hc₀.trans (le_max_right _ _)
  have hLoss : 0 ≤ loss := mul_nonneg (Nat.cast_nonneg _) hl
  obtain ⟨hm,hcap,hu,hd⟩ := branches (m := m) (b := b) (s := s)
    σ encode Z B cap size displacement ((2:ℝ)^(-(precision * R^Tprime))) sensitivity
    hb₀ hs hd₀ (by positivity) hc₀ hbase letters old changed hexpand hlocal ideal hchange hideal
  exact earlyN5SampledCost92 (m := m) (b := b) (s := s) σ x encode digits Z v C out input
    M loss height bits U₀ T displacement precision R Tprime hm hLoss hd₀ hu hd hrep hb hv hc hcap ho hi
end Q484.Smooth
