import EarlyN5Descending37
import Q484Recovery104AdjointStation
import Q484Recovery104PhysicalBudget

namespace Q484.Compression.BoxInputs
open scoped Classical NumberField
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

theorem recovery104JointRound {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    {E L K : Type} [AddCommGroup E] [Module ℂ E] [Field K] [NumberField K]
    {s ρ : ℕ} (z : Fin s → Bool)
    (box : Submodule ℂ E) (basis : Module.Basis (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)) ℂ box)
    (n : ℕ) (hm : 0 < m)
    (r : (Fin s × Bool) → ℕ) (hs : ∀ i, (2 : ℤ)^(r i) * n < (m : ℤ)^k)
    (d : (Fin s × Bool) → ℕ → Fin k → ℤ)
    (hd : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      (∀ j p, (Q484.Smooth.digitFactor m (d i a j) j p).natAbs ≤ m) ∧
      (2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a = ∑ j, ∏ p, Q484.Smooth.digitFactor m (d i a j) j p)
    (encode : (Fin s × Bool) → ((Fin k → ℤ) ⊕ Finset (Fin k)) → L)
    (code : Bool → L → Ξ) (letter : Bool → L → Module.End ℂ box)
    (P : Bool → (Fin s × Bool) → Module.End ℂ box)
    (correction : (Fin s × Bool) → Matrix X X ℂ)
    (imageBasis : ∀ i, Module.Basis (Fin ρ) ℂ (LinearMap.range (correction i).mulVecLin))
    (orth : ∀ i, Orthonormal ℂ (fun j =>
      (WithLp.toLp 2 ((imageBasis i j).val) : EuclideanSpace ℂ X)))
    (bound : ℝ) (hc : ∀ i x y, ‖correction i x y‖ ≤ bound)
    (ι : K →+* ℂ) (ii : K) (hi : ι ii = Complex.I) (precision : ℕ)
    (loss : Fin s → ℕ) :
    letI := u.finΛ
    letI := u.decΛ
    let station := fun i => (i, z i)
    (∀ b j, LinearMap.toMatrix basis basis (letter b j) = u.R * u.data.1 (code b j) * u.C) →
    (∀ b i, LinearMap.toMatrix basis basis (P b i) = u.R * correction i * u.C) →
    (∀ i, ∀ a ∈ Finset.range (2*n+1),
      ∀ j ∈ (Q484.Smooth.digitLetters m (d (station i) a)).map (encode (station i)),
        ∃ P rect : Matrix (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N))
          (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)) ℂ,
          u.R * u.data.1 (code false j) * u.C - u.R * u.data.1 (code true j) * u.C = P + rect ∧
          (P.rank + rect.rank) * N ≤ loss i * N) →
    let w := fun (i : Fin s × Bool) (a : ℕ) =>
      Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a (Q484.Smooth.cosineMass n) i.2
    let left := fun i => Matrix.of (fun x j => (imageBasis i j).val x)
    let right := fun i => (left i).conjTranspose * correction i
    let err := 2 / (2 : ℝ)^precision
    let denom := Ideal.span {(↑((2 : ℕ)^precision) : 𝓞 K)}
    ∃ (digitsOf : (Fin s × Bool) → ℤ → List L) (v : (Fin s × Bool) → ℕ → K)
      (A : (Fin s × Bool) → Matrix X (Fin ρ) K) (B : (Fin s × Bool) → Matrix (Fin ρ) X K),
      (∀ i, ∀ a ∈ Finset.range (2*n+1),
        digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a) =
          (Q484.Smooth.digitLetters m (d i a)).map (encode i)) ∧
      (∀ i a, a ∈ Finset.range (2*n+1) → Q484.Smooth.IdealClears denom (v i a)) ∧
      (∀ i x j, Q484.Smooth.IdealClears denom (A i x j)) ∧
      (∀ i j x, Q484.Smooth.IdealClears denom (B i j x)) ∧
      (∀ i a, ‖w i a - ι (v i a)‖ ≤ err) ∧
      (∀ i x j, ‖left i x j - ι (A i x j)‖ ≤ err) ∧
      (∀ i j x, ‖right i j x - ι (B i j x)‖ ≤ err) ∧
      (∀ i (τ : K →+* ℂ), ((A i * B i).map τ).rank ≤ (correction i).rank) ∧
      let terms := Finset.range (2*n+1)
      let word := fun (i : Fin s × Bool) (a : ℕ) =>
        digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)
      let path := List.ofFn (fun j : Fin s => station j.rev)
      let physical := fun b i => correction i +
        ∑ a ∈ terms, w i a • (((word i a).map (code b)).map u.data.1).prod
      let boxOp := fun b i => P b i + ∑ a ∈ terms, w i a • ((word i a).map (letter b)).prod
      let rounded := fun (τ : K →+* ℂ) b i => (A (station i) * B (station i)).map τ +
        ∑ a ∈ terms, τ (v (station i) a) • (((word (station i) a).map (code b)).map u.data.1).prod
      let p := List.ofFn (fun j : Fin s => j.rev)
      ((path.map (physical false)).prod - (path.map (physical true)).prod).rank =
        Module.finrank ℂ (LinearMap.range ((path.map (boxOp false)).prod - (path.map (boxOp true)).prod)) ∧
      ∀ τ : K →+* ℂ, ((p.map (rounded τ false)).prod - (p.map (rounded τ true)).prod).rank ≤
        (p.map (fun i => (2*n+1) * (k * (3 * 2^k) * loss i))).sum := by
  letI := u.finΛ
  letI := u.decΛ
  intro station hl hp h w left right err denom
  obtain ⟨digitsOf, _, _, freq, _, pathEq, rankEq⟩ :=
    earlyN5Descending37 u box basis n hm r hs d hd encode Prod.snd code letter P
      (fun _ => correction) s station hl hp
  obtain ⟨v, A, B, hv, ha, hb, hw, hA, hB, hrank, _⟩ :=
    Q484.Tensor.recovery104AdjointStation (U := L) ι ii hi precision
      (fun _ => Finset.range (2*n+1)) w correction imageBasis orth bound hc
  refine ⟨digitsOf, v, A, B, freq, hv, ha, hb, hw, hA, hB, hrank, ?_⟩
  intro terms word path physical boxOp rounded p
  constructor
  · have eq := congrArg₂ (fun M N : Matrix X X ℂ => (M - N).rank)
      (pathEq false) (pathEq true)
    exact eq.trans rankEq
  · intro τ
    exact recovery104PhysicalBudget u n (fun i => r (station i)) (fun i => d (station i))
      (fun i => encode (station i)) (fun i => digitsOf (station i))
      (fun i => freq (station i)) code τ z (fun i b => v (i,b)) (fun _ _ => ρ)
      (fun i b => A (i,b)) (fun i b => B (i,b)) loss h

end Q484.Compression.BoxInputs
