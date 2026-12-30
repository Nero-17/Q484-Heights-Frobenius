import EarlyN5CarriedFrequency34
import EarlyN5CosineStation25
import Q484.Smooth.FullTransfer

namespace Q484.Compression.BoxInputs
open Q484.Smooth Q484.Unnumbered20
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5FixedCarried35 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    {H b s l : ℕ} {Y F Letter : Type} [Fintype Y] [Fintype F] [DecidableEq F]
    (e : X ≃ Fin H × Y) (f : (Fin b → Fin N) ↪ F)
    (A : Matrix Y F ℂ) (B : Matrix F Y ℂ) (x ρ : ℝ) (hx : 0 ≤ x)
    (principal : Fin (b*s) × Bool → ℤ → Matrix X X ℂ)
    (hE : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ((distinguishedLift e (fullWaveTerm f A B t z) - principal t z).rank : ℝ) ≤ ρ)
    (t : Fin l → Fin (b*s) × Bool) (digitsOf : Fin (b*s) × Bool → ℤ → List Letter)
    (encode : Bool → Letter → Ξ) (p : List (Fin l)) :
    let n := ⌊x^3/2⌋₊
    let freq := fun j a => (2 : ℤ)^(waveBit (t j)) * kernelFreq n a
    let w := fun j a => bitWeight centeredLength n a (cosineMass n) (t j).2
    let E := fun j => fullGridLeft e f A * Matrix.diagonal (gridValue N s b H x (t j)) *
      fullGridRight e f B - ∑ a ∈ waveIndices x, w j a • principal (t j) (freq j a)
    letI := u.finΛ
    letI := u.decΛ
    let T := fun z => u.R * u.data.1 z * u.C
    (∀ j, ((E j).rank : ℝ) ≤ H * ((8 * (1/x) * N + 4 * (2 : ℝ)^(waveBit (t j))) *
        (N : ℝ)^(b-1)) + (waveIndices x).card * ρ) ∧
    ∀ c : Bool,
      let M := fun j a => (((digitsOf (t j) (freq j a)).map (encode c)).map T).prod
      (p.map (fun j => u.R * E j * u.C + ∑ a ∈ waveIndices x, w j a • M j a)).prod =
        ∑ choice : Fin p.length → Option (↥(waveIndices x)),
          (List.ofFn (fun j =>
            (choice j).elim (1 : ℂ) (fun a => w (p.get j) a.val) •
            (choice j).elim (u.R * E (p.get j) * u.C) (fun a => M (p.get j) a.val))).prod := by
  intro n freq w E
  letI := u.finΛ
  letI := u.decΛ
  intro T
  constructor
  · intro j
    obtain ⟨bounds, arc⟩ := earlyN5CosineStation25 e f A B x hx (t j)
    rw [fullWaveStation_expand] at arc
    exact waveRank (waveIndices x) (w j) _
      (fun a => distinguishedLift e (fullWaveTerm f A B (t j) (freq j a)))
      (fun a => principal (t j) (freq j a)) _ ρ arc
      (fun a ha => hE (t j) _ (bounds a ha).2)
  · exact earlyN5CarriedFrequency34 u n t digitsOf encode (fun _ => E) p

end Q484.Compression.BoxInputs
