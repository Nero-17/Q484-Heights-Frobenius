import Q484Recovery104OriginalPad
import Q484Recovery104SampleZero
import Q484Recovery104ReverseError

namespace Q484.Compression.BoxInputs
open scoped Classical NumberField
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

theorem recovery104ZeroReverse {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    {E L K : Type} [AddCommGroup E] [Module ℂ E] [Field K] [NumberField K]
    {s : ℕ} (z : Fin s → Bool)
    (box : Submodule ℂ E) (basis : Module.Basis (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)) ℂ box)
    (original : Module.Basis X ℂ box)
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
    (bound : ℝ) (hc : ∀ i x y, ‖correction i x y‖ ≤ bound)
    (ι : K →+* ℂ) (ii : K) (hi : ι ii = Complex.I) (precision : ℕ)
    (loss : Fin s → ℕ) :
    letI := u.finΛ
    letI := u.decΛ
    let station := fun i => (i, z i)
    (LinearMap.toMatrix basis original (LinearMap.id : Module.End ℂ box) = u.C) →
    (∀ b j, LinearMap.toMatrix original original (letter b j) = u.data.1 (code b j)) →
    (∀ b i, LinearMap.toMatrix original original (P b i) = correction i) →
    (∀ i, ∀ a ∈ Finset.range (2*n+1),
      ∀ j ∈ (Q484.Smooth.digitLetters m (d (station i) a)).map (encode (station i)),
        ∃ P rect : Matrix (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N))
          (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)) ℂ,
          u.R * u.data.1 (code false j) * u.C - u.R * u.data.1 (code true j) * u.C = P + rect ∧
          (P.rank + rect.rank) * N ≤ loss i * N) →
    ∃ imageBasis : ∀ i, Module.Basis (Fin (correction i).rank) ℂ
        (LinearMap.range (correction i).mulVecLin),
      (∀ i, Orthonormal ℂ (fun j =>
        (WithLp.toLp 2 ((imageBasis i j).val) : EuclideanSpace ℂ X))) ∧
    let w := fun (i : Fin s × Bool) (a : ℕ) =>
      Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a (Q484.Smooth.cosineMass n) i.2
    let left := fun i => Matrix.of (fun x j => (imageBasis i j).val x)
    let right := fun i => (left i).conjTranspose * correction i
    let err := 2 / (2 : ℝ)^precision
    let denom := Ideal.span {(↑((2 : ℕ)^precision) : 𝓞 K)}
    (∀ i, left i * right i = correction i) ∧
    ∃ (digitsOf : (Fin s × Bool) → ℤ → List L) (v : (Fin s × Bool) → ℕ → K)
      (A : ∀ i, Matrix X (Fin (correction i).rank) K) (B : ∀ i, Matrix (Fin (correction i).rank) X K),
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
      (∀ i (letters : ℕ → List L) (T : L → Matrix X X K) (E₀ : ℕ → Matrix X X K) x y,
        ‖Q484.Tensor.weightedWords (Finset.range (2*n+1)) (w i) (correction i) letters
          (fun j => (T j).map ι) (fun a => (E₀ a).map ι) x y -
          ι (Q484.Tensor.weightedWords (Finset.range (2*n+1)) (v i) (A i * B i) letters T E₀ x y)‖ ≤
          Fintype.card (Fin (correction i).rank) * (1 * err + err * ((Fintype.card X : ℝ) * bound + err)) +
          ∑ a ∈ Finset.range (2*n+1), err * ‖(((letters a).map (fun j => (T j).map ι)).prod *
            (E₀ a).map ι) x y‖) ∧
      (∀ i (ρ : ℕ) (hiρ : (correction i).rank ≤ ρ) (τ : K →+* ℂ),
        Q484.Tensor.embedCols (Fin.castLEEmb hiρ) ((A i).map τ) *
          Q484.Tensor.embedRows (Fin.castLEEmb hiρ) ((B i).map τ) = (A i * B i).map τ) ∧
      (∀ ρ (h : ∀ i, (correction i).rank ≤ ρ),
        ∃ (paddedLeft : (Fin s × Bool) → Matrix X (Fin ρ) K)
          (paddedRight : (Fin s × Bool) → Matrix (Fin ρ) X K),
          (∀ i x j, Q484.Smooth.IdealClears denom (paddedLeft i x j)) ∧
          (∀ i j x, Q484.Smooth.IdealClears denom (paddedRight i j x)) ∧
          (∀ i, paddedLeft i * paddedRight i = A i * B i) ∧
          (∀ i (τ : K →+* ℂ),
            (paddedLeft i).map τ = Q484.Tensor.embedCols (Fin.castLEEmb (h i)) ((A i).map τ) ∧
            (paddedRight i).map τ = Q484.Tensor.embedRows (Fin.castLEEmb (h i)) ((B i).map τ) ∧
            (paddedLeft i).map τ * (paddedRight i).map τ = (A i * B i).map τ ∧
            ((paddedLeft i).map τ * (paddedRight i).map τ).rank ≤ (correction i).rank) ∧
          let samples := fun b (i : Fin s × Bool) a =>
            ((((Q484.Smooth.digitLetters m (d i a)).map (encode i)).map (code b)).map u.data.1).prod
          ∀ i, (correction (station i)).rank = 0 →
            correction (station i) = 0 ∧
            A (station i) * B (station i) = 0 ∧
            paddedLeft (station i) * paddedRight (station i) = 0 ∧
            (∀ τ : K →+* ℂ,
              (paddedLeft (station i)).map τ * (paddedRight (station i)).map τ = 0) ∧
            ∀ b x y,
              ‖(∑ a ∈ Finset.range (2*n+1), w (station i) a • samples b (station i) a) x y -
                (∑ a ∈ Finset.range (2*n+1), ι (v (station i) a) • samples b (station i) a) x y‖ ≤
                ∑ a ∈ Finset.range (2*n+1), err * ‖samples b (station i) a x y‖) ∧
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
      (∀ i b x y,
        ‖physical b (station i) x y - rounded ι b i x y‖ ≤
          Fintype.card (Fin (correction (station i)).rank) *
            (1 * err + err * ((Fintype.card X : ℝ) * bound + err)) +
          ∑ a ∈ terms, err *
            ‖(((word (station i) a).map (code b)).map u.data.1).prod x y‖) ∧
      ((path.map (physical false)).prod - (path.map (physical true)).prod).rank =
        Module.finrank ℂ (LinearMap.range ((path.map (boxOp false)).prod - (path.map (boxOp true)).prod)) ∧
      (∀ τ : K →+* ℂ, ((p.map (rounded τ false)).prod - (p.map (rounded τ true)).prod).rank ≤
        (p.map (fun i => (2*n+1) * (k * (3 * 2^k) * loss i))).sum) ∧
      ∀ M δ : ℝ, 1 ≤ M → 0 ≤ δ →
        (∀ i b x y,
          Fintype.card (Fin (correction (station i)).rank) *
            (1 * err + err * ((Fintype.card X : ℝ) * bound + err)) +
          ∑ a ∈ terms, err *
            ‖(((word (station i) a).map (code b)).map u.data.1).prod x y‖ ≤ δ) →
        (∀ i b x y, ‖physical b (station i) x y‖ + δ ≤ M) →
        let total := (Fintype.card X : ℝ)^s * (s + 1 : ℕ) * M^s * δ
        (∀ b x y, ‖(path.map (physical b)).prod x y -
          (p.map (rounded ι b)).prod x y‖ ≤ total) ∧
        ∀ x y, ‖((path.map (physical false)).prod - (path.map (physical true)).prod) x y -
          ((p.map (rounded ι false)).prod - (p.map (rounded ι true)).prod) x y‖ ≤ 2 * total := by
  letI := u.finΛ
  letI := u.decΛ
  intro station changeBasis letterOriginal correctionOriginal budget
  obtain ⟨imageBasis, orth, restore, digitsOf, v, A, B, freq, hv, ha, hb, hw,
    hA, hB, hrank, hWord, hpad, uniform, hpath⟩ :=
    recovery104OriginalPad u z box basis original n hm r hs d hd encode code letter P
      correction bound hc ι ii hi precision loss changeBasis letterOriginal correctionOriginal budget
  refine ⟨imageBasis, orth, ?_⟩
  intro w left right err denom
  refine ⟨restore, digitsOf, v, A, B, freq, hv, ha, hb, hw, hA, hB, hrank,
    hWord, hpad, ?_, ?_⟩
  · intro ρ h
    obtain ⟨paddedLeft, paddedRight, hl, hr, prod, mapped⟩ := uniform ρ h
    refine ⟨paddedLeft, paddedRight, hl, hr, prod, mapped, ?_⟩
    intro samples i hz
    have branch := Q484.Tensor.recovery104SampleZero z correction imageBasis orth
      v A B n precision ι bound w
      (fun j a => digitsOf j ((2 : ℤ)^(r j) * Q484.Smooth.kernelFreq n a))
      (fun j a => (Q484.Smooth.digitLetters m (d j a)).map (encode j))
      code u.data.1 freq hpath.1 ρ (fun j => h (station j)) i hz
    refine ⟨branch.1, branch.2.1, (prod (station i)).trans branch.2.1, ?_, branch.2.2.2⟩
    intro τ
    rw [(mapped (station i) τ).1, (mapped (station i) τ).2.1]
    exact branch.2.2.1 τ

  intro terms word path physical boxOp rounded p
  refine ⟨hpath.1, hpath.2.1, hpath.2.2, ?_⟩
  intro M δ hM hdlt hcharge hphysical
  exact Q484.Compression.recovery104ReverseError station physical rounded ι
    (fun i b x y =>
      Fintype.card (Fin (correction (station i)).rank) *
        (1 * err + err * ((Fintype.card X : ℝ) * bound + err)) +
      ∑ a ∈ terms, err *
        ‖(((word (station i) a).map (code b)).map u.data.1).prod x y‖)
    hpath.1 M δ hM hdlt hcharge hphysical

end Q484.Compression.BoxInputs
