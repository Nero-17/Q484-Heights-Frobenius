import EarlyN5SampledBranches94
import EarlyN5UniformCost95
import EarlyN5DisplacementReadout96
import EarlyN5FixedReadout97
namespace Q484.Smooth
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem earlyN5SecondReadout98 : ∀ (target a : ℝ), 0 < target →
    ∃ Tprime : ℝ, target + 1 < Tprime ∧ (a+2) + 1 < Tprime ∧
    ∀ {K I E Ξ Ω : Type} [Field K] [Fintype I] [DecidableEq I]
    [Fintype E] [DecidableEq E] {m k b s : ℕ} (σ : K →+* ℂ) (x : ℝ)
    (encode : Fin (b*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (digits : Fin (b*s) × Bool → ℤ → List Ξ) (Z : Bool → Ξ → Matrix I I K)
    (v : Fin (b*s) × Bool → ℕ → K) (C : Fin (b*s) × Bool → Matrix I I K)
    (out : Matrix E I K) (input : Matrix I E K)
    (B size displacement sensitivity precision R : ℝ) (height bits U₀ T : ℕ)
    (w r d₀ : ℕ) (distance : ℝ)
    (hp : 1 ≤ precision) (hr : 2 ≤ R)
    (hm : 2 ≤ m) (hw : (w : ℝ) * Real.sqrt r ≤ m)
    (hscale : precision * R^Tprime ≤ (m : ℝ)^3)
    (hdist : distance ≤ (2:ℝ)^(-(precision * R^Tprime)))
    (hdir : displacement ≤ distance + (w : ℝ) * Real.sqrt r * m * (2 : ℝ)^(-(2 * (m : ℝ)^3)))
    (he : Fintype.card E = 2^(b*s) * d₀)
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
    (hi : ∀ τ : K →+* ℂ, ∀ i j, ‖τ (input i j)‖ ≤ (2 : ℝ)^height + 2 / 2^bits),
    let L := max ((Fintype.card I : ℝ)^k * (k+1 : ℕ) * size^k) sensitivity
    let cap := (2 : ℝ)^(U₀/2+((2*U₀+2*height+T+1)+1))
    let M := max 1 (max cap ((Fintype.card I : ℝ) * (B + L * 2)))
    let loss := (Fintype.card I : ℝ) * L
    let n := ⌊x^3/2⌋₊
    let length := max 1 (k*(3*2^k))
    let A := fun c (t : Fin (b*s) × Bool) => ∑ a ∈ waveIndices x,
      v t a • ((digits t ((2 : ℤ)^(waveBit t) * kernelFreq n a)).map (Z c)).prod
    Real.sqrt (↑(2^(b*s) * (Fintype.card E * Fintype.card E) : ℕ) : ℝ) ≤ (2 : ℝ)^(precision * R^a) →
    (Fintype.card E : ℝ) * Fintype.card I ≤ (2 : ℝ)^(precision * R^a) →
    ((2 : ℝ)^height + 2 / 2^bits)^2 ≤ (2 : ℝ)^(precision * R^a) →
    (↑((2*n+1+1)^(b*s) : ℕ) : ℝ) *
      (((b*s : ℕ) : ℝ)*(2*M^length)^(b*s)*(2*((length : ℝ)*M^length*loss))) ≤
      (2 : ℝ)^(precision * R^a) →
    displacement ≤ 1 ∧
    Real.sqrt (∑ a, ‖σ (sliceK (A false + C) word out input a) -
      σ (sliceK (A true + C) word out input a)‖ ^ 2) ≤
      (2 : ℝ)^(-(precision * R ^ target)) := by
  intro target a ht
  obtain ⟨Tprime,hT,ha,absorb⟩ := Q484.Unnumbered20.earlyN5DisplacementReadout96 target (a+2) ht
  refine ⟨Tprime,hT,ha,?_⟩
  intro K I E Ξ Ω field finI decI finE decE m k b s σ x encode digits Z v C out input
    B size displacement sensitivity precision R height bits U₀ T w r d₀ distance
    hp hr hm hw hscale hdist hdir he hb₀ hs hd hc₀ hbase letters old changed hexpand hlocal
    ideal hchange hideal hrep hb hv hc ho hi L cap M loss n length A hout hdim hend hpaths
  have hp0 : 0 ≤ precision := by linarith
  have hr0 : 0 < R := by linarith
  have hL : 0 ≤ L := hc₀.trans (le_max_right _ _)
  have hl : 0 ≤ loss := mul_nonneg (Nat.cast_nonneg _) hL
  have hm1 : 1 ≤ M := le_max_left _ _
  refine absorb R precision hr hp m w r hm hw hscale
    (fun i => σ (sliceK (A false + C) word out input i))
    (fun i => σ (sliceK (A true + C) word out input i))
    distance displacement _ hdist hdir hd le_rfl ?_
  intro hd1
  have h := earlyN5UniformCost95 (@earlyN5SampledBranches94) (m := m) (b := b) (s := s)
    σ x encode digits Z v C out input B size displacement sensitivity precision R Tprime
    height bits U₀ T hp0 hr0 hd1 hb₀ hs hd hc₀ hbase letters old changed hexpand hlocal
    ideal hchange hideal hrep hb hv hc ho hi
  exact h.trans (Q484.Unnumbered20.earlyN5FixedReadout97 (E := E) (I := I)
    b s d₀ n k height bits precision R a M loss hp0 hr hm1 hl he hout hdim hend hpaths
    (displacement + (2 : ℝ)^(-(precision * R^Tprime))) (by positivity))

end Q484.Smooth
