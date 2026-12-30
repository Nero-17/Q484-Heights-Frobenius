import EarlyN5CanonicalWitness80
import EarlyN5WindowEntry80
import Q484.Smooth.FullTransfer
import Q484.Smooth.WeightedNorm
import Q484.Smooth.FourierTest
namespace Q484.Smooth
open Q484.Compression Finset Matrix
open scoped NumberField Matrix.Norms.L2Operator
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem earlyN5PhysicalRound86 (physical : ∀ (cosine : ∀ {H m N s : ℕ} [NeZero N] {Y F I : Type}
    [Fintype I] [Fintype Y] [Fintype F] [DecidableEq F]
    (e : I ≃ Fin H × Y) (f : (Fin m → Fin N) ↪ F)
    (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (x : ℝ) (hx : 0 ≤ x) (t : Fin (m*s) × Bool),
    let n := ⌊x^3/2⌋₊
    let r := ((finProdFinEquiv (m := m) (n := s)).symm t.1).2.val
    let w := fun k => bitWeight centeredLength n k (cosineMass n) t.2
    let u := fun k => (2 : ℤ)^r * kernelFreq n k
    (∀ k ∈ range (2*n+1), ‖w k‖ ≤ 1 ∧ |u k| ≤ (2 : ℤ)^r * n) ∧
    ((fullGridLeft e f A * Matrix.diagonal (gridValue N s m H x t) * fullGridRight e f D -
      distinguishedLift e (fullWaveStation f A D x t w u)).rank : ℝ) ≤
      H * ((8 * (1/x) * N + 4 * (2 : ℝ)^r) * (N:ℝ)^(m-1)))
    {H m N s r : ℕ} [NeZero N] {Y F I : Type} [Fintype I] [Fintype Y] [Fintype F] [DecidableEq F]
    (e : I ≃ Fin H × Y) (f : (Fin m → Fin N) ↪ F)
    (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (x ρ : ℝ) (hx : 0 ≤ x)
    (E : Fin (m*s) × Bool → ℤ → Matrix I I ℂ)
    {B : ℝ} {M : ℕ} (hda : D * A = 1)
    (ha : ∀ i j, ‖A i j‖ ≤ B) (hd : ∀ i j, ‖D i j‖ ≤ B)
    (hM : (N : ℝ)^m * B ≤ 2^M)
    (hE : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ((distinguishedLift e (fullWaveTerm f A D t u) - E t u).rank : ℝ) ≤ ρ)
    (hbudget : H * ((8 * (1/x) * N + 4 * (2 : ℝ)^(s-1)) * (N : ℝ)^(m-1)) +
      (waveIndices x).card * ρ ≤ (r : ℝ)),
    let L := fullGridLeft e f A
    let R := fullGridRight e f D
    let n := ⌊x^3/2⌋₊
    let u := fun (t : Fin (m*s) × Bool) a => (2 : ℤ)^(waveBit t) * kernelFreq n a
    let w := fun (t : Fin (m*s) × Bool) a => bitWeight centeredLength n a (cosineMass n) t.2
    R * L = 1 ∧ (∀ i j, ‖L i j‖ ≤ 2^M) ∧ (∀ i j, ‖R i j‖ ≤ 2^M) ∧
    ∀ t : Fin (m*s) × Bool,
      (L * Matrix.diagonal (gridValue N s m H x t) * R -
        ∑ a ∈ waveIndices x, w t a • E t (u t a)).rank ≤ r)
    (cosine : ∀ {H m N s : ℕ} [NeZero N] {Y F I : Type}
    [Fintype I] [Fintype Y] [Fintype F] [DecidableEq F]
    (e : I ≃ Fin H × Y) (f : (Fin m → Fin N) ↪ F)
    (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (x : ℝ) (hx : 0 ≤ x) (t : Fin (m*s) × Bool),
    let n := ⌊x^3/2⌋₊
    let r := ((finProdFinEquiv (m := m) (n := s)).symm t.1).2.val
    let w := fun k => bitWeight centeredLength n k (cosineMass n) t.2
    let u := fun k => (2 : ℤ)^r * kernelFreq n k
    (∀ k ∈ range (2*n+1), ‖w k‖ ≤ 1 ∧ |u k| ≤ (2 : ℤ)^r * n) ∧
    ((fullGridLeft e f A * Matrix.diagonal (gridValue N s m H x t) * fullGridRight e f D -
      distinguishedLift e (fullWaveStation f A D x t w u)).rank : ℝ) ≤
      H * ((8 * (1/x) * N + 4 * (2 : ℝ)^r) * (N:ℝ)^(m-1)))
    {H m N s r : ℕ} [NeZero N] {Y F I : Type} [Fintype I] [Fintype Y] [Fintype F] [DecidableEq F]
    (e : I ≃ Fin H × Y) (f : (Fin m → Fin N) ↪ F)
    (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (x ρ : ℝ) (hx : 0 ≤ x)
    (E : Fin (m*s) × Bool → ℤ → Matrix I I ℂ)
    {B : ℝ} {M : ℕ} (hda : D * A = 1)
    (ha : ∀ i j, ‖A i j‖ ≤ B) (hd : ∀ i j, ‖D i j‖ ≤ B)
    (hM : (N : ℝ)^m * B ≤ 2^M)
    (hE : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ((distinguishedLift e (fullWaveTerm f A D t u) - E t u).rank : ℝ) ≤ ρ)
    (hbudget : H * ((8 * (1/x) * N + 4 * (2 : ℝ)^(s-1)) * (N : ℝ)^(m-1)) +
      (waveIndices x).card * ρ ≤ (r : ℝ)) 
    {K Ξ : Type} [Field K] [NumberField K] [DecidableEq I] [Nonempty (sliceData H m N s)]
    (σ : K →+* ℂ) (ii : K) (hii : σ ii = Complex.I) (bits : ℕ)
    {base k U P T : ℕ}
    (encode : Fin (m*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (digits : Fin (m*s) × Bool → ℤ → List Ξ) (Z : Ξ → Matrix I I K)
    (W δ : ℝ) (hW : 1 ≤ W)
    (hz : ∀ t l, boundedLetter base l → ∀ i j, ‖σ (Z (encode t l) i j)‖ ≤ W)
    (hrep : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → ∃ v : Fin k → ℤ,
      (∀ p q, (digitFactor base (v p) p q).natAbs ≤ base) ∧
      u = (∑ p, ∏ q, digitFactor base (v p) p q) ∧
      digits t u = (digitLetters base v).map (encode t))
    (he : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ i j, ‖E t u i j - σ (((digits t u).map Z).prod i j)‖ ≤ δ)
    (hsmall : ((waveIndices x).card : ℝ) * (δ + (2 / (2 : ℝ)^bits) * (((Fintype.card I : ℝ)*W+1)^(k*(3*2^k)))) ≤ 1 / 2^(P+1))
    (hsize : ((waveIndices x).card : ℝ) * (δ + (((Fintype.card I : ℝ)*W+1)^(k*(3*2^k)))) ≤ 2^T)
    (hrd : r ≤ 2^U) (hbits : P+U+(2*U+2*M+T+1)+4 ≤ bits)
    (hcard : Fintype.card I ≤ 2^(U/2)) (hn : m*s+1 ≤ U)
    (hu : 1024 ≤ U) (hm : U^400 ≤ 2*U+2*M+1) (hp : (2*U+2*M+1)*U^3 ≤ P)
    (hx' : (U:ℝ)^1203 ≤ x^3) :
    let L := fullGridLeft e f A
    let R := fullGridRight e f D
    let n := ⌊x^3/2⌋₊
    let u := fun (t : Fin (m*s) × Bool) a => (2 : ℤ)^(waveBit t) * kernelFreq n a
    let w := fun (t : Fin (m*s) × Bool) a => bitWeight centeredLength n a (cosineMass n) t.2
    ∃ v : Fin (m*s) × Bool → ℕ → K,
      (∀ t a, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (v t a)) ∧
      (∀ t a (τ : K →+* ℂ), ‖τ (v t a)‖ ≤ 1 + 2 / (2 : ℝ)^bits) ∧
    ∃ C : Fin (m*s) × Bool → Matrix I I K,
      (∀ t j l, ‖σ (C t j l) - (L * Matrix.diagonal (gridValue N s m H x t) * R -
        ∑ a ∈ waveIndices x, w t a • E t (u t a)) j l‖ ≤ 1 / (2:ℝ)^(P+1)) ∧
      (∀ i b, ‖(C (i,b)).map σ‖ ≤ (2 : ℝ)^(U/2+((2*U+2*M+T+1)+1))) ∧
      (∀ t, ‖(C t).map σ - (L * Matrix.diagonal (gridValue N s m H x t) * R -
        ∑ a ∈ waveIndices x, w t a • E t (u t a))‖ ≤ (Fintype.card I:ℝ)*(1/(2:ℝ)^(P+1))) ∧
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
  intro L R n u w
  obtain ⟨hRL,hl,hr,hrank⟩ := physical cosine (s := s) (r := r) e f A D x ρ hx E hda ha hd hM hE hbudget
  have hentry := earlyN5WindowEntry80 (m := base) x σ Z encode digits W hW hz hrep
  have hw (t : Fin (m*s) × Bool) (a : ℕ) : ‖w t a‖ ≤ 1 :=
    cosineBitWeight_norm n a t.2
  have window (t : Fin (m*s) × Bool) (a : ℕ) (ha' : a ∈ waveIndices x) :
      |u t a| ≤ (2 : ℤ)^(waveBit t) * n :=
    kernelFreq_scaled_le n a (waveBit t) ha'
  refine earlyN5CanonicalWitness80 σ ii hii bits N s m H x L R (waveIndices x) w
    (fun t a => E t (u t a)) (fun t a => ((digits t (u t a)).map Z).prod)
    hRL hl hr hw (fun t a h => he t _ (window t a h))
    (fun t a h => hentry t _ (window t a h)) hsmall hrank ?_ hrd hbits hcard hn hu hm hp hx hx'
  intro t i j
  exact (weighted_entry_norm (waveIndices x) (w t) (fun a => E t (u t a))
    (fun a => (((digits t (u t a)).map Z).prod).map σ) (fun a _ => hw t a)
    (fun a h => he t _ (window t a h)) (fun a h => hentry t _ (window t a h)) i j).trans hsize

end Q484.Smooth
