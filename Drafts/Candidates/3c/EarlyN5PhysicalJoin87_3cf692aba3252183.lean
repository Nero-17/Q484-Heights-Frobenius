import EarlyN5GridPhysicalWitness85
import EarlyN5PhysicalRound86
import EarlyN5PhysicalRank83
import EarlyN5CosineStation25
namespace Q484.Smooth
open Q484.Compression Q484.Readout
open scoped NumberField Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 18000000
theorem earlyN5PhysicalJoin87 {H n N s k m J : ℕ} [NeZero N] {σ Λ F K I κ : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] (W : Type) [Fintype W] [DecidableEq W]
    [Fintype σ] [DecidableEq σ] [Fintype Λ] [DecidableEq Λ]
    [Fintype F] [DecidableEq F] [Field K]
    (full : Finset σ) (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J)) ≃ Fin H)
    (e : I ≃ Fin H × (↥full → Fin m × Λ))
    (key : Fin n ↪ (Fin k → κ))
    (v : ↥full → Λ → Fin n → ZMod N) (H₀ : ↥full → Fin n → ℂ)
    (rest : W → (Fin k → κ) → (↥full → Λ) → ℂ × (σ → ℂ))
    (b : W → Fin k → κ → ℂ)
    (f : (Fin n → Fin N) ↪ F)
    (A : Matrix (↥full → Fin m × Λ) F ℂ) (D : Matrix F (↥full → Fin m × Λ) ℂ)
    (hda : D * A = 1)
    (hA : ∀ y i, A y (f i) = ∏ r : ↥full, Complex.exp (2 * Real.pi * Complex.I *
      (∑ p, ((i p).val : ZMod N) * v r (y r).2 p).val / N) *
      characterJet m (∑ p, ((i p).val : ℂ) * H₀ r p) (y r).1)
    (U V : Matrix (Fin H) (Fin H) ℂ) (huv : U * V = 1) (hvu : V * U = 1)
    (τ : K →+* ℂ) (r : ℕ) (B δ : ℝ) (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    {Ξ : Type} (Z : Ξ → Matrix I I K)
    (encode : Fin (n*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    [NumberField K] [Nonempty (sliceData H n N s)]
    (x ρ ε : ℝ) (hx : 0 ≤ x) (ii : K) (hii : τ ii = Complex.I)
    (bits U₀ M P₀ T r₀ : ℕ) (B₀ W₀ : ℝ)
    (ha : ∀ i j, ‖A i j‖ ≤ B₀) (hd : ∀ i j, ‖D i j‖ ≤ B₀)
    (hM : (N : ℝ)^n * B₀ ≤ 2^M)
    (hbudget : H * ((8 * (1/x) * N + 4 * (2 : ℝ)^(s-1)) * (N : ℝ)^(n-1)) +
      (waveIndices x).card * ρ ≤ (r₀ : ℝ))
    (hW : 1 ≤ W₀)
    (hz : ∀ t l, boundedLetter m l → ∀ i j, ‖τ (Z (encode t l) i j)‖ ≤ W₀)
    (hsmall : ((waveIndices x).card : ℝ) * (ε + (2 / (2 : ℝ)^bits) * (((Fintype.card I : ℝ)*W₀+1)^(k*(3*2^k)))) ≤ 1 / 2^(P₀+1))
    (hsize : ((waveIndices x).card : ℝ) * (ε + (((Fintype.card I : ℝ)*W₀+1)^(k*(3*2^k)))) ≤ 2^T)
    (hrd : r₀ ≤ 2^U₀) (hbits : P₀+U₀+(2*U₀+2*M+T+1)+4 ≤ bits)
    (hcard : Fintype.card I ≤ 2^(U₀/2)) (hn : n*s+1 ≤ U₀)
    (hu₀ : 1024 ≤ U₀) (hm₀ : U₀^400 ≤ 2*U₀+2*M+1) (hp₀ : (2*U₀+2*M+1)*U₀^3 ≤ P₀)
    (hx' : (U₀:ℝ)^1203 ≤ x^3)
    (hm : 0 < m) (hu : ∀ (t : Fin (n*s) × Bool) (u : ℤ), |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → u.natAbs < m^k)
    (hε : (Fintype.card I : ℝ)^(k * (3 * 2^k)) * (k * (3 * 2^k) + 1 : ℕ) *
            (B + δ)^(k * (3 * 2^k)) * δ ≤ ε) :
    let window := fun (t : Fin (n*s) × Bool) (u : ℤ) => |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊
    let X := (RetainedBox full m J × (↥full → Λ)) × W
    let e₀ := passiveEquiv (spectatorEquiv (orbitEquiv full m J Λ) W) idx
    let C := passiveTransport e e₀ U
    let R := passiveTransport e₀ e V
    let q := fun t : Fin (n*s) × Bool =>
      coordinatePhase (gridCoefficient full key v H₀ rest) b (key (gridActive t))
    let P := fun t l => C * selectionAlphabet N Finset.univ (q t) (spectatorAction W (labelAction full m J)) l * R
    let loss := fun u : ℤ =>
          H * (Fintype.card (Fin n → Fin N) * u.natAbs +
            (Fintype.card (↥full → Fin m × Λ) - Fintype.card (Fin n → Fin N)) * N) +
          k * (Fintype.card (X × (Fin k → Fin N)) * (2^k * (k*m))) +
            k * (3 * 2^k) * r * N
    (∀ t u, window t u → (loss u : ℝ) ≤ ρ * N) →
    (∀ t l, boundedLetter m l → ∀ i j, ‖P t l i j‖ ≤ B) →
    (∀ t l, boundedLetter m l → ∃ L E : Matrix I I ℂ,
      (Z (encode t l)).map τ = P t l + L + E ∧ L.rank ≤ r ∧ ∀ i j, ‖E i j‖ ≤ δ) →
    ∃ digits : Fin (n*s) × Bool → ℤ → List Ξ, ∃ E : Fin (n*s) × Bool → ℤ → Matrix I I ℂ,
      (∀ t u, window t u → ((distinguishedLift e (fullWaveTerm f A D t u) - E t u).rank : ℝ) ≤ ρ) ∧
      (∀ t u, window t u → ∀ i j, ‖E t u i j - τ (((digits t u).map Z).prod i j)‖ ≤ ε) ∧
      (∀ t u, (digits t u).length ≤ k * (3 * 2^k)) ∧
      (∀ t u, ∀ a ∈ digits t u, ∃ l, boundedLetter m l ∧ encode t l = a) ∧
      (∀ t u, window t u → ∃ d : Fin k → ℤ,
        (∀ j i, (digitFactor m (d j) j i).natAbs ≤ m) ∧
        u = (∑ j, ∏ i, digitFactor m (d j) j i) ∧
        digits t u = (digitLetters m d).map (encode t)) ∧
    let L := fullGridLeft e f A
    let R := fullGridRight e f D
    let freq := ⌊x^3/2⌋₊
    let u := fun (t : Fin (n*s) × Bool) a => (2 : ℤ)^(waveBit t) * kernelFreq freq a
    let w := fun (t : Fin (n*s) × Bool) a => bitWeight centeredLength freq a (cosineMass freq) t.2
    ∃ v : Fin (n*s) × Bool → ℕ → K,
      (∀ t a, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (v t a)) ∧
      (∀ t a (τ : K →+* ℂ), ‖τ (v t a)‖ ≤ 1 + 2 / (2 : ℝ)^bits) ∧
    ∃ C : Fin (n*s) × Bool → Matrix I I K,
      (∀ t j l, ‖τ (C t j l) - (L * Matrix.diagonal (gridValue N s n H x t) * R -
        ∑ a ∈ waveIndices x, w t a • E t (u t a)) j l‖ ≤ 1 / (2:ℝ)^(P₀+1)) ∧
      (∀ i b, ‖(C (i,b)).map τ‖ ≤ (2 : ℝ)^(U₀/2+((2*U₀+2*M+T+1)+1))) ∧
      (∀ t, ‖(C t).map τ - (L * Matrix.diagonal (gridValue N s n H x t) * R -
        ∑ a ∈ waveIndices x, w t a • E t (u t a))‖ ≤ (Fintype.card I:ℝ)*(1/(2:ℝ)^(P₀+1))) ∧
    ∃ out : Matrix (sliceEndpoint H n N s) I K, ∃ input : Matrix I (sliceEndpoint H n N s) K,
      (∀ t (τ : K →+* ℂ), ((C t).map τ).rank ≤ r₀) ∧
      (∀ t j k, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)})^2) (C t j k)) ∧
      (∀ j k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (out j k)) ∧
      (∀ j k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (input j k)) ∧
      (∀ t (τ : K →+* ℂ) j k, ‖τ (C t j k)‖ ≤ (r₀ : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
        (2^(2*U₀+2*M+T+1) + 2 / (2 : ℝ)^bits)) ∧
      (∀ τ : K →+* ℂ, ∀ j k, ‖τ (out j k)‖ ≤ 2^M + 2 / (2 : ℝ)^bits) ∧
      (∀ τ : K →+* ℂ, ∀ j k, ‖τ (input j k)‖ ≤ 2^M + 2 / (2 : ℝ)^bits) ∧
      Real.sqrt (∑ a, ‖τ (sliceK ((fun t => ∑ j ∈ waveIndices x,
        v t j • ((digits t (u t j)).map Z).prod) + C) word out input a) - exactTest N s n H a‖^2) ≤
        1 / (2 : ℝ)^(U₀^400) * Real.sqrt (∑ a, ‖exactTest N s n H a‖^2) := by
  intro window X e₀ C R q P loss hR hp hw
  obtain ⟨digits,E,hE,he,hlen,hletters,hrep⟩ :=
    earlyN5GridPhysicalWitness85 W full idx e key v H₀ rest b f A D hda hA U V huv hvu
      τ r B δ hB hδ Z encode window ρ ε hm hu hε hR hp hw
  refine ⟨digits,E,hE,he,hlen,hletters,hrep,?_⟩
  exact earlyN5PhysicalRound86 @earlyN5PhysicalRank83 @Q484.Unnumbered20.earlyN5CosineStation25
    (s := s) (r := r₀) (base := m) (U := U₀) (P := P₀) (T := T) (M := M)
    e f A D x ρ hx E hda ha hd hM hE hbudget τ ii hii bits encode digits Z W₀ ε hW hz hrep he
    hsmall hsize hrd hbits hcard hn hu₀ hm₀ hp₀ hx'
end Q484.Smooth
