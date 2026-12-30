import EarlyN5SampledCost92
import EarlyN5SampledLetters93
namespace Q484.Smooth
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
theorem earlyN5UniformCost95 (branches : ∀ {K I Ξ Ω : Type} [Field K] [Fintype I] [DecidableEq I]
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
    (hp : 0 ≤ precision) (hr : 0 < R) (hd1 : displacement ≤ 1)
    (hb₀ : 0 ≤ B) (hs : 1 ≤ size) (hd : 0 ≤ displacement) (hc₀ : 0 ≤ sensitivity)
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
    let L := max ((Fintype.card I : ℝ)^k * (k+1 : ℕ) * size^k) sensitivity
    let cap := (2 : ℝ)^(U₀/2+((2*U₀+2*height+T+1)+1))
    let M := max 1 (max cap ((Fintype.card I : ℝ) * (B + L * 2)))
    let loss := (Fintype.card I : ℝ) * L
    let n := ⌊x^3/2⌋₊
    let length := max 1 (k*(3*2^k))
    let A := fun c (t : Fin (b*s) × Bool) => ∑ a ∈ waveIndices x,
      v t a • ((digits t ((2 : ℤ)^(waveBit t) * kernelFreq n a)).map (Z c)).prod
    Real.sqrt (∑ a, ‖σ (sliceK (A false + C) word out input a) -
      σ (sliceK (A true + C) word out input a)‖ ^ 2) ≤
      Real.sqrt (↑(2^(b*s) * (Fintype.card E * Fintype.card E) : ℕ) : ℝ) *
        ((↑((2*n+1+1)^(b*s) : ℕ) : ℝ) * ((Fintype.card E : ℝ) * Fintype.card I * ((2 : ℝ)^height + 2 / 2^bits)^2 *
          ((((b*s : ℕ) : ℝ)*(2*M^length)^(b*s)*(2*((length : ℝ)*M^length*loss)))*(displacement + (2:ℝ)^(-(precision * R^Tprime)))))) := by
  intro L cap M loss
  have he : 0 ≤ (2:ℝ)^(-(precision * R^Tprime)) := by positivity
  have he1 : (2:ℝ)^(-(precision * R^Tprime)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))
  have hL : 0 ≤ L := hc₀.trans (le_max_right _ _)
  obtain ⟨_,_,hu,hsub⟩ := branches (m := m) (b := b) (s := s) σ encode Z B cap size
    displacement _ sensitivity hb₀ hs hd he hc₀ hbase letters old changed hexpand hlocal ideal hchange hideal
  have hM : 1 ≤ M := le_max_left _ _
  have hcap : cap ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  refine earlyN5SampledCost92 (m := m) (b := b) (s := s) σ x encode digits Z v C out input
    M loss height bits U₀ T displacement precision R Tprime hM
    (mul_nonneg (by positivity) hL) hd ?_ hsub hrep hb hv hc hcap ho hi
  intro c t l hl
  exact (hu c t l hl).trans (max_le hM (max_le hcap
    ((mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (show displacement + (2:ℝ)^(-(precision * R^Tprime)) ≤ 2 by linarith only [hd1, he1]) hL))
      (Nat.cast_nonneg _)).trans ((le_max_right _ _).trans (le_max_right _ _)))))
end Q484.Smooth
