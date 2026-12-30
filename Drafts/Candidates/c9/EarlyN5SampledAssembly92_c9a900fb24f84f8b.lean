import Q484.Tensor.SampledScale
import Q484.Scales.Dyadic
import Q484.Scales.CoordinateGrid
import EarlyN5PhysicalRound86
import EarlyN5PhysicalRank83
import EarlyN5CosineStation25
import Q484.Smooth.GridStream
import Q484.Smooth.LetterWitness
import Q484.Stopping.JointGridInput
namespace Q484.Tensor
open Q484.Tensor Q484.Smooth Q484.Compression Q484.Stopping Q484.Readout Q484.Scales Filter
open scoped Classical NumberField Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000
theorem earlyN5SampledAssembly92 (endpoint : ∀ (lastBit : ∀ {H n N s r : ℕ} {x ρ R : ℝ}
    (hns : 0 < n*s) (hx : x^3 = R) (hR : 0 < R)
    (hdy : (2:ℝ)^s * R^20 ≤ N)
    (hr : ∀ t : Fin (n*s) × Bool,
      H * ((8 * (1/x) * N + 4 * (2:ℝ)^(waveBit t)) * (N:ℝ)^(n-1)) +
        (waveIndices x).card * ρ ≤ (r:ℝ)),
    H * ((8 * (1/x) * N + 4 * (2:ℝ)^(s-1)) * (N:ℝ)^(n-1)) +
      (waveIndices x).card * ρ ≤ (r:ℝ) ∧
    ∀ t : Fin (n*s) × Bool, ∀ u : ℤ, |u| ≤ (2:ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      2 * R^19 * (u.natAbs:ℝ) ≤ N) {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k b : ℕ} (hk : 2 ≤ k) (hb : 0 < b) (c : ℕ) {C E T : ℝ}
    (hC : 1 ≤ C) (hT : C+1 < T) (hE : C ≤ E),
    ∀ᶠ i in atTop,
    let m₂ := seq i
    let N := m₂^k
    let U := auxU k m₂
    let R := smoothR m₂
    let y := gridY m₂
    let s₀ := gridS k m₂
    let m₀ := b * ⌈(Q484.Scales.X m₂)^3⌉₊^k
    let J₂ := jetOrder m₂
    let L := (1+⌈(Q484.Scales.X m₂)^3⌉₊)^k
    let n := k*(3*2^k)
    let Z := ⌈(m₂:ℝ)*R^E⌉₊
    let M := 2*⌈(m₂:ℝ)*R^C⌉₊
    let P₀ := (2*U+2*M+1)*U^3
    let T₀ := U+(U/2+Z+1)*n+1
    let bits := P₀+U+(2*U+2*M+T₀+1)+4
    let B₀ := (2:ℝ)^((U/2+Z+1)*n)
    let δ := 1/(2:ℝ)^(P₀+U+2)
    ∀ [NeZero N] {H : ℕ} {I σ η W : Type}
      [Fintype I] [DecidableEq I] [Fintype σ] [DecidableEq σ] [Fintype η] [DecidableEq η]
      [Fintype W] [DecidableEq W] (S : AddSubgroup (η → ZMod N)) [Fintype S]
      (h : η → ℂ), sampledBounds h m₂ k N S → S.index = m₂ →
      Fintype.card η = b → k * Fintype.card η ≤ c →
      ∀ (full : Finset σ), full.card = ⌈(Q484.Scales.X m₂)^3⌉₊^k →
      (fullᶜ).card ≤ L → Fintype.card W ≤ m₂^(c*L) →
      ∀ (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J₂)) ≃ Fin H)
      (e : I ≃ Fin H × (↥full → Fin m₂ × Multiplicative S))
      (coord : Fin m₀ ↪ ↥full × η), 0 < H →
      ∀ (rr : ℕ) (B₁ δ₁ C₀ : ℝ), 1 ≤ B₁ → 0 ≤ δ₁ → 0 ≤ C₀ →
      C₀ ≤ (2:ℝ)^((m₂:ℝ)*R^E) → B₁ ≤ (2:ℝ)^((m₂:ℝ)*R^C) →
      δ₁ ≤ (2:ℝ)^(-(m₂:ℝ)*R^T) → (rr:ℝ)/Fintype.card I ≤ (R^18)⁻¹ →
      let ρ := (Fintype.card I:ℝ)/R^10
      let r := coordinateRank H m₀ N s₀ y ρ
      let X := (RetainedBox full m₂ J₂ × (↥full → Multiplicative S)) × W
      let loss := fun u : ℤ =>
          H * (Fintype.card (Fin m₀ → Fin N) * u.natAbs +
            (Fintype.card (↥full → Fin m₂ × Multiplicative S) - Fintype.card (Fin m₀ → Fin N)) * N) +
          k * (Fintype.card (X × (Fin k → Fin N)) * (2^k * (k*m₂))) + k * (3 * 2^k) * rr * N
      1 ≤ max 1 C₀ ∧ C₀ ≤ max 1 C₀ ∧
      H*((8*(1/y)*N+4*(2:ℝ)^(s₀-1))*(N:ℝ)^(m₀-1)) +
        (waveIndices y).card * ρ ≤ (r:ℝ) ∧
      ((waveIndices y).card:ℝ) * (δ + (2/(2:ℝ)^bits)*(((Fintype.card I:ℝ)*max 1 C₀+1)^n)) ≤ 1/2^(P₀+1) ∧
      ((waveIndices y).card:ℝ) * (δ+(((Fintype.card I:ℝ)*max 1 C₀+1)^n)) ≤ 2^T₀ ∧
      0 < m₂ ∧
      (∀ t : Fin (m₀*s₀) × Bool, ∀ u : ℤ, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ → u.natAbs < m₂^k) ∧
      (Fintype.card I:ℝ)^n * (n+1:ℕ) * (B₁+δ₁)^n * δ₁ ≤ δ ∧
      (N:ℝ)^m₀ * Real.exp (((k:ℝ)+6)*m₂*Real.log m₂) ^ Fintype.card (↥full) ≤ 2^M ∧
      ((waveIndices y).card:ℝ) * (δ + (2/(2:ℝ)^bits)*B₀) ≤ 1/2^(P₀+1) ∧
      ((waveIndices y).card:ℝ) * (δ+B₀) ≤ 2^T₀ ∧
      (∀ t : Fin (m₀*s₀) × Bool, H*((8*(1/y)*N+4*(2:ℝ)^(waveBit t))*(N:ℝ)^(m₀-1)) +
          (waveIndices y).card * ρ ≤ r) ∧
      r ≤ 2^U ∧ P₀+U+(2*U+2*M+T₀+1)+4 ≤ bits ∧
      Fintype.card I ≤ 2^(U/2) ∧ m₀*s₀+1 ≤ U ∧ 1024 ≤ U ∧ U^400 ≤ 2*U+2*M+1 ∧
      (2*U+2*M+1)*U^3 ≤ P₀ ∧ 0 ≤ y ∧ (U:ℝ)^1203 ≤ y^3 ∧
      ((Fintype.card I:ℝ)*max 1 C₀+1)^n ≤ B₀ ∧
      (∀ t : Fin (m₀*s₀) × Bool, ∀ u : ℤ, |u| ≤ (2:ℤ)^(waveBit t) * ⌊y^3/2⌋₊ → (loss u:ℝ) ≤ ρ*N) ∧
      r ≤ Fintype.card I / (8*U^500) ∧
      (bits:ℝ) ≤ (m₂:ℝ)*R^(E+1) ∧
      ((U+U*(m₀*s₀+1)+(M+1)*2+(3*U+2*M+T₀+4)*(m₀*s₀)+1:ℕ):ℝ) ≤ (m₂:ℝ)*R^(E+1) ∧
      ((3*U+2*M+2*T₀+5:ℕ):ℝ) ≤ (m₂:ℝ)*R^(E+1) ∧ (waveIndices y).card ≤ 2^U)
    (varying : ∀ {H n N s k m J : ℕ} [NeZero N] {σ η K I κ : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] (W : Type) [Fintype W] [DecidableEq W]
    [Fintype σ] [DecidableEq σ] [Fintype η] [DecidableEq η]
    [Field K] (S : AddSubgroup (η → ZMod N)) [Fintype S] (h : η → ℂ) (hs : sampledBounds h m k N S)
    (full : Finset σ) (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J)) ≃ Fin H)
    (e : I ≃ Fin H × (↥full → Fin m × (Multiplicative S)))
    (key : Fin n ↪ (Fin k → κ))
    (coord : Fin n ↪ ↥full × η)
    (rest : Fin (n*s) × Bool → W → (Fin k → κ) → (↥full → (Multiplicative S)) → ℂ × (σ → ℂ))
    (b : Fin (n*s) × Bool → W → Fin k → κ → ℂ)
    (U V : Fin (n*s) × Bool → Matrix (Fin H) (Fin H) ℂ) (huv : ∀ t, U t * V t = 1) (hvu : ∀ t, V t * U t = 1)
    (τ : K →+* ℂ) (r : ℕ) (B δ : ℝ) (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    {Ξ : Type} (Z : Ξ → Matrix I I K)
    (encode : Fin (n*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    [NumberField K] [Nonempty (sliceData H n N s)]
    (x ρ ε : ℝ) (hx : 0 ≤ x) (ii : K) (hii : τ ii = Complex.I)
    (bits U₀ M P₀ T r₀ : ℕ) (W₀ : ℝ)
    (hM : (N : ℝ)^n * (Real.exp (((k:ℝ)+6)*m*Real.log m) ^ Fintype.card (↥full)) ≤ 2^M)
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
            (B + δ)^(k * (3 * 2^k)) * δ ≤ ε),
    let window := fun (t : Fin (n*s) × Bool) (u : ℤ) => |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊
    let A := jointMatrix (fun _ : ↥full => sampleForward (latticePair S) (latticeNode h) m)
    let bound := Real.exp (((k:ℝ)+6)*m*Real.log m) ^ Fintype.card (↥full)
    let v := fun (r : ↥full) (g : Multiplicative S) (p : Fin n) =>
      if (coord p).1 = r then g.toAdd.val (coord p).2 else 0
    let H₀ := fun (r : ↥full) (p : Fin n) => if (coord p).1 = r then h (coord p).2 else 0
    let X := (RetainedBox full m J × (↥full → (Multiplicative S))) × W
    let e₀ := passiveEquiv (spectatorEquiv (orbitEquiv full m J (Multiplicative S)) W) idx
    let C := fun t => passiveTransport e e₀ (U t)
    let R := fun t => passiveTransport e₀ e (V t)
    let q := fun t : Fin (n*s) × Bool =>
      coordinatePhase (gridCoefficient full key v H₀ (rest t)) (b t) (key (gridActive t))
    let P := fun t l => C t * selectionAlphabet N Finset.univ (q t) (spectatorAction W (labelAction full m J)) l * R t
    let loss := fun u : ℤ =>
          H * (Fintype.card (Fin n → Fin N) * u.natAbs +
            (Fintype.card (↥full → Fin m × (Multiplicative S)) - Fintype.card (Fin n → Fin N)) * N) +
          k * (Fintype.card (X × (Fin k → Fin N)) * (2^k * (k*m))) +
            k * (3 * 2^k) * r * N
    (∀ t u, window t u → (loss u : ℝ) ≤ ρ * N) →
    (∀ t l, boundedLetter m l → ∀ i j, ‖P t l i j‖ ≤ B) →
    (∀ t l, boundedLetter m l → ∃ L E : Matrix I I ℂ,
      (Z (encode t l)).map τ = P t l + L + E ∧ L.rank ≤ r ∧ ∀ i j, ‖E i j‖ ≤ δ) →
    ∃ D : Matrix (↥full → Multiplicative (η → ZMod N)) (↥full → Fin m × Multiplicative S) ℂ,
      D * A = 1 ∧ A * D = 1 ∧ (∀ y i, ‖A y i‖ ≤ bound) ∧ (∀ i y, ‖D i y‖ ≤ bound) ∧
    let f := jointFrequency coord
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
        1 / (2 : ℝ)^(U₀^400) * Real.sqrt (∑ a, ‖exactTest N s n H a‖^2))
    (lastBit : ∀ {H n N s r : ℕ} {x ρ R : ℝ}
    (hns : 0 < n*s) (hx : x^3 = R) (hR : 0 < R)
    (hdy : (2:ℝ)^s * R^20 ≤ N)
    (hr : ∀ t : Fin (n*s) × Bool,
      H * ((8 * (1/x) * N + 4 * (2:ℝ)^(waveBit t)) * (N:ℝ)^(n-1)) +
        (waveIndices x).card * ρ ≤ (r:ℝ)),
    H * ((8 * (1/x) * N + 4 * (2:ℝ)^(s-1)) * (N:ℝ)^(n-1)) +
      (waveIndices x).card * ρ ≤ (r:ℝ) ∧
    ∀ t : Fin (n*s) × Bool, ∀ u : ℤ, |u| ≤ (2:ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      2 * R^19 * (u.natAbs:ℝ) ≤ N) {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k b : ℕ} (hk : 2 ≤ k) (hb : 0 < b) (c : ℕ) {C E T : ℝ}
    (hC : 1 ≤ C) (hT : C+1 < T) (hE : C ≤ E) :
    ∀ᶠ i in atTop,
    let m₂ := seq i
    let N := m₂^k
    let U := auxU k m₂
    let R := smoothR m₂
    let y := gridY m₂
    let s₀ := gridS k m₂
    let m₀ := b * ⌈(Q484.Scales.X m₂)^3⌉₊^k
    let J₂ := jetOrder m₂
    let L := (1+⌈(Q484.Scales.X m₂)^3⌉₊)^k
    let n := k*(3*2^k)
    let Z := ⌈(m₂:ℝ)*R^E⌉₊
    let M := 2*⌈(m₂:ℝ)*R^C⌉₊
    let P₀ := (2*U+2*M+1)*U^3
    let T₀ := U+(U/2+Z+1)*n+1
    let bits := P₀+U+(2*U+2*M+T₀+1)+4
    let B₀ := (2:ℝ)^((U/2+Z+1)*n)
    let δ := 1/(2:ℝ)^(P₀+U+2)
    ∀ [NeZero N] {H : ℕ} {I σ η W : Type}
      [Fintype I] [DecidableEq I] [Fintype σ] [DecidableEq σ] [Fintype η] [DecidableEq η]
      [Fintype W] [DecidableEq W] (S : AddSubgroup (η → ZMod N)) [Fintype S]
      (h : η → ℂ), sampledBounds h m₂ k N S → S.index = m₂ →
      Fintype.card η = b → k * Fintype.card η ≤ c →
      ∀ (full : Finset σ), full.card = ⌈(Q484.Scales.X m₂)^3⌉₊^k →
      (fullᶜ).card ≤ L → Fintype.card W ≤ m₂^(c*L) →
      ∀ (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J₂)) ≃ Fin H)
      (e : I ≃ Fin H × (↥full → Fin m₂ × Multiplicative S))
      (coord : Fin m₀ ↪ ↥full × η), 0 < H →
      ∀ (rr : ℕ) (B₁ δ₁ C₀ : ℝ), 1 ≤ B₁ → 0 ≤ δ₁ → 0 ≤ C₀ →
      C₀ ≤ (2:ℝ)^((m₂:ℝ)*R^E) → B₁ ≤ (2:ℝ)^((m₂:ℝ)*R^C) →
      δ₁ ≤ (2:ℝ)^(-(m₂:ℝ)*R^T) → (rr:ℝ)/Fintype.card I ≤ (R^18)⁻¹ →
      let ρ := (Fintype.card I:ℝ)/R^10
      let r := coordinateRank H m₀ N s₀ y ρ
      (r ≤ Fintype.card I / (8*U^500) ∧
      (bits:ℝ) ≤ (m₂:ℝ)*R^(E+1) ∧
      ((U+U*(m₀*s₀+1)+(M+1)*2+(3*U+2*M+T₀+4)*(m₀*s₀)+1:ℕ):ℝ) ≤ (m₂:ℝ)*R^(E+1) ∧
      ((3*U+2*M+2*T₀+5:ℕ):ℝ) ≤ (m₂:ℝ)*R^(E+1) ∧ (waveIndices y).card ≤ 2^U) ∧
      ∀ {κ K Ξ : Type} [Fintype κ] [DecidableEq κ] [Field K] [NumberField K]
        [Nonempty (sliceData H m₀ N s₀)]
        (key : Fin m₀ ↪ (Fin k → κ))
        (rest : Fin (m₀*s₀) × Bool → W → (Fin k → κ) → (↥full → Multiplicative S) → ℂ × (σ → ℂ))
        (bmat : Fin (m₀*s₀) × Bool → W → Fin k → κ → ℂ)
        (Umat Vmat : Fin (m₀*s₀) × Bool → Matrix (Fin H) (Fin H) ℂ)
        (huv : ∀ t, Umat t * Vmat t = 1) (hvu : ∀ t, Vmat t * Umat t = 1)
        (τ : K →+* ℂ) (ii : K) (hii : τ ii = Complex.I)
        (Zmat : Ξ → Matrix I I K)
        (encode : Fin (m₀*s₀) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ),
        (∀ t l, boundedLetter m₂ l → ∀ i j, ‖τ (Zmat (encode t l) i j)‖ ≤ C₀) →
    let window := fun (t : Fin (m₀*s₀) × Bool) (u : ℤ) => |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊
    let A := jointMatrix (fun _ : ↥full => sampleForward (latticePair S) (latticeNode h) m₂)
    let bound := Real.exp (((k:ℝ)+6)*m₂*Real.log m₂) ^ Fintype.card (↥full)
    let v := fun (rr : ↥full) (g : Multiplicative S) (p : Fin m₀) =>
      if (coord p).1 = rr then g.toAdd.val (coord p).2 else 0
    let H₀ := fun (rr : ↥full) (p : Fin m₀) => if (coord p).1 = rr then h (coord p).2 else 0
    let X := (RetainedBox full m₂ J₂ × (↥full → (Multiplicative S))) × W
    let e₀ := passiveEquiv (spectatorEquiv (orbitEquiv full m₂ J₂ (Multiplicative S)) W) idx
    let C := fun t => passiveTransport e e₀ (Umat t)
    let R := fun t => passiveTransport e₀ e (Vmat t)
    let q := fun t : Fin (m₀*s₀) × Bool =>
      coordinatePhase (gridCoefficient full key v H₀ (rest t)) (bmat t) (key (gridActive t))
    let P := fun t l => C t * selectionAlphabet N Finset.univ (q t) (spectatorAction W (labelAction full m₂ J₂)) l * R t
    (∀ t l, boundedLetter m₂ l → ∀ i j, ‖P t l i j‖ ≤ B₁) →
    (∀ t l, boundedLetter m₂ l → ∃ L E : Matrix I I ℂ,
      (Zmat (encode t l)).map τ = P t l + L + E ∧ L.rank ≤ rr ∧ ∀ i j, ‖E i j‖ ≤ δ₁) →
    ∃ D : Matrix (↥full → Multiplicative (η → ZMod N)) (↥full → Fin m₂ × Multiplicative S) ℂ,
      D * A = 1 ∧ A * D = 1 ∧ (∀ y i, ‖A y i‖ ≤ bound) ∧ (∀ i y, ‖D i y‖ ≤ bound) ∧
    let f := jointFrequency coord
    ∃ digits : Fin (m₀*s₀) × Bool → ℤ → List Ξ, ∃ E : Fin (m₀*s₀) × Bool → ℤ → Matrix I I ℂ,
      (∀ t u, window t u → ((distinguishedLift e (fullWaveTerm f A D t u) - E t u).rank : ℝ) ≤ ρ) ∧
      (∀ t u, window t u → ∀ i j, ‖E t u i j - τ (((digits t u).map Zmat).prod i j)‖ ≤ δ) ∧
      (∀ t u, (digits t u).length ≤ k * (3 * 2^k)) ∧
      (∀ t u, ∀ a ∈ digits t u, ∃ l, boundedLetter m₂ l ∧ encode t l = a) ∧
      (∀ t u, window t u → ∃ d : Fin k → ℤ,
        (∀ j i, (digitFactor m₂ (d j) j i).natAbs ≤ m₂) ∧
        u = (∑ j, ∏ i, digitFactor m₂ (d j) j i) ∧
        digits t u = (digitLetters m₂ d).map (encode t)) ∧
    let L := fullGridLeft e f A
    let R := fullGridRight e f D
    let freq := ⌊y^3/2⌋₊
    let u := fun (t : Fin (m₀*s₀) × Bool) a => (2 : ℤ)^(waveBit t) * kernelFreq freq a
    let w := fun (t : Fin (m₀*s₀) × Bool) a => bitWeight centeredLength freq a (cosineMass freq) t.2
    ∃ v : Fin (m₀*s₀) × Bool → ℕ → K,
      (∀ t a, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (v t a)) ∧
      (∀ t a (τ : K →+* ℂ), ‖τ (v t a)‖ ≤ 1 + 2 / (2 : ℝ)^bits) ∧
    ∃ C : Fin (m₀*s₀) × Bool → Matrix I I K,
      (∀ t j l, ‖τ (C t j l) - (L * Matrix.diagonal (gridValue N s₀ m₀ H y t) * R -
        ∑ a ∈ waveIndices y, w t a • E t (u t a)) j l‖ ≤ 1 / (2:ℝ)^(P₀+1)) ∧
      (∀ i bmat, ‖(C (i,bmat)).map τ‖ ≤ (2 : ℝ)^(U/2+((2*U+2*M+T₀+1)+1))) ∧
      (∀ t, ‖(C t).map τ - (L * Matrix.diagonal (gridValue N s₀ m₀ H y t) * R -
        ∑ a ∈ waveIndices y, w t a • E t (u t a))‖ ≤ (Fintype.card I:ℝ)*(1/(2:ℝ)^(P₀+1))) ∧
    ∃ out : Matrix (sliceEndpoint H m₀ N s₀) I K, ∃ input : Matrix I (sliceEndpoint H m₀ N s₀) K,
      (∀ t (τ : K →+* ℂ), ((C t).map τ).rank ≤ r) ∧
      (∀ t j k, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)})^2) (C t j k)) ∧
      (∀ j k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (out j k)) ∧
      (∀ j k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (input j k)) ∧
      (∀ t (τ : K →+* ℂ) j k, ‖τ (C t j k)‖ ≤ (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
        (2^(2*U+2*M+T₀+1) + 2 / (2 : ℝ)^bits)) ∧
      (∀ τ : K →+* ℂ, ∀ j k, ‖τ (out j k)‖ ≤ 2^M + 2 / (2 : ℝ)^bits) ∧
      (∀ τ : K →+* ℂ, ∀ j k, ‖τ (input j k)‖ ≤ 2^M + 2 / (2 : ℝ)^bits) ∧
      Real.sqrt (∑ a, ‖τ (sliceK ((fun t => ∑ j ∈ waveIndices y,
        v t j • ((digits t (u t j)).map Zmat).prod) + C) word out input a) - exactTest N s₀ m₀ H a‖^2) ≤
        1 / (2 : ℝ)^(U^400) * Real.sqrt (∑ a, ‖exactTest N s₀ m₀ H a‖^2) := by
  filter_upwards [endpoint @lastBit scale hk hb c hC hT hE] with i hscale
  intro m₂ N U R y s₀ m₀ J₂ L n Z M P₀ T₀ bits B₀ δ nz H I σ η W _ _ _ _ _ _ _ _
  intro S _ h hs hi hη hκ full hf hrest hW₂ idx e coord hH rr B₁ δ₁ C₀ hB₁ hδ₁ hC₀
  intro hlevel hbase hround budget ρ r
  obtain ⟨hW,hle,hbudget,hsmall,hsize,hm,hu,hε,hM,_,_,_,hrd,hbits,hcard,hn,
    hu₀,hm₀,hp₀,hx,hx',_,hR,hcost⟩ :=
    hscale S h hs hi hη hκ full hf hrest hW₂ idx e coord hH rr B₁ δ₁ C₀ hB₁ hδ₁ hC₀
      hlevel hbase hround budget
  refine ⟨hcost, ?_⟩
  intro κ K Ξ _ _ _ _ _ key rest bmat Umat Vmat huv hvu τ ii hii Zmat encode hz
  have hjoin := varying (s := s₀) W S h hs full idx e key coord rest bmat Umat Vmat huv hvu
    τ rr B₁ δ₁ hB₁ hδ₁ Zmat encode y ρ δ hx ii hii bits U M P₀ T₀ r (max 1 C₀)
    hM hbudget hW (fun t l hl i j => (hz t l hl i j).trans hle) hsmall hsize hrd hbits
    hcard hn hu₀ hm₀ hp₀ hx' hm hu hε
  exact hjoin hR
end Q484.Tensor
