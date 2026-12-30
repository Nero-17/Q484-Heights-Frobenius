import Q484Recovery104ImageBasis
import Q484Recovery104OriginalRound
import Q484Recovery104PadDenominator
import Q484Recovery104ImageProjection

namespace Q484.Compression.BoxInputs
open scoped Classical NumberField
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

theorem recovery104OriginalPad {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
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
          ∀ i (τ : K →+* ℂ),
            (paddedLeft i).map τ = Q484.Tensor.embedCols (Fin.castLEEmb (h i)) ((A i).map τ) ∧
            (paddedRight i).map τ = Q484.Tensor.embedRows (Fin.castLEEmb (h i)) ((B i).map τ) ∧
            (paddedLeft i).map τ * (paddedRight i).map τ = (A i * B i).map τ ∧
            ((paddedLeft i).map τ * (paddedRight i).map τ).rank ≤ (correction i).rank) ∧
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
      ∀ τ : K →+* ℂ, ((p.map (rounded τ false)).prod - (p.map (rounded τ true)).prod).rank ≤
        (p.map (fun i => (2*n+1) * (k * (3 * 2^k) * loss i))).sum := by
  letI := u.finΛ
  letI := u.decΛ
  intro station changeBasis letterOriginal correctionOriginal budget
  obtain ⟨imageBasis, orth⟩ := Q484.Tensor.recovery104ImageBasis correction
  obtain ⟨digitsOf, v, A, B, freq, hv, ha, hb, hw, hA, hB, hrank, hWord, hpad, hpath⟩ :=
    recovery104OriginalRound u z box basis original n hm r hs d hd encode code letter P
      correction imageBasis orth bound hc ι ii hi precision loss
      changeBasis letterOriginal correctionOriginal budget
  refine ⟨imageBasis, orth, ?_⟩
  intro w left right err denom
  have restore (i : Fin s × Bool) : left i * right i = correction i :=
    Q484.Tensor.recovery104ImageProjection (Z := Unit) (fun _ => correction i)
      (fun _ => imageBasis i) (fun _ => orth i) ()
  refine ⟨restore, digitsOf, v, A, B, freq, hv, ha, hb, hw, hA, hB, hrank,
    ?_, hpad, ?_, hpath⟩
  · intro i letters T E₀ x y
    have he := hWord i letters T E₀ x y
    exact (congrArg (fun M : Matrix X X ℂ =>
      ‖Q484.Tensor.weightedWords (Finset.range (2*n+1)) (w i) M letters
        (fun j => (T j).map ι) (fun a => (E₀ a).map ι) x y -
        ι (Q484.Tensor.weightedWords (Finset.range (2*n+1)) (v i) (A i * B i)
          letters T E₀ x y)‖) (restore i)).symm.le.trans he
  intro ρ h
  let e := fun i => Fin.castLEEmb (h i)
  let paddedLeft := fun i => (Matrix.of (fun x j =>
    ∑ t, if j = e i t then A i x t else 0) : Matrix X (Fin ρ) K)
  let paddedRight := fun i => (Matrix.of (fun j x =>
    ∑ t, if j = e i t then B i t x else 0) : Matrix (Fin ρ) X K)
  have pad (i : Fin s × Bool) :=
    Q484.Tensor.recovery104PadDenominator correction v A B n precision hv ha hb i ρ (h i)
  have prod (i : Fin s × Bool) (τ : K →+* ℂ) :
      (paddedLeft i).map τ * (paddedRight i).map τ = (A i * B i).map τ := by
    have hl : (paddedLeft i).map τ = Q484.Tensor.embedCols (e i) ((A i).map τ) :=
      ((pad i).2.2.2 τ).1
    have hr : (paddedRight i).map τ = Q484.Tensor.embedRows (e i) ((B i).map τ) :=
      ((pad i).2.2.2 τ).2
    rw [hl, hr]
    exact hpad i ρ (h i) τ
  refine ⟨paddedLeft, paddedRight, fun i => (pad i).2.1, fun i => (pad i).2.2.1, ?_, ?_⟩
  · intro i
    ext x y
    apply ι.injective
    have eq := congrArg (fun M : Matrix X X ℂ => M x y) (prod i ι)
    simpa only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul] using eq
  · intro i τ
    exact ⟨((pad i).2.2.2 τ).1, ((pad i).2.2.2 τ).2, prod i τ,
      by rw [prod i τ]; exact hrank i τ⟩

end Q484.Compression.BoxInputs
