import Q484Recovery104RoundedChoice
import EarlyN5ExtendDigits35

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem recovery104FrequencyChoice {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    {E Register Shift : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (box : Submodule ℂ E)
    (basis : Module.Basis (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)) ℂ box)
    {s : ℕ} (n : ℕ) (d : Fin s → ℕ → Fin k → ℤ)
    (encode : Fin s → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Bool ⊕ (Register × Shift))
    (code : Bool → (Bool ⊕ (Register × Shift)) → Ξ)
    (r : Fin s → ℕ) (hm : 0 < m) (hs : ∀ i, (2 : ℤ)^(r i) * n < (m : ℤ)^k)
    (hd : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      (∀ j p, (Q484.Smooth.digitFactor m (d i a j) j p).natAbs ≤ m) ∧
      (2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a =
        ∑ j, ∏ p, Q484.Smooth.digitFactor m (d i a j) j p)
    (z : Fin s → Bool) (weight : Fin s → Bool → ℕ → ℂ)
    {ρ : ℕ} (width : Fin s → Bool → ℕ) (hwidth : ∀ i, width i (z i) ≤ ρ)
    (left : ∀ i b, Matrix X (Fin (width i b)) ℂ)
    (right : ∀ i b, Matrix (Fin (width i b)) X ℂ)
    (loss : Fin s → ℕ)
    {Y Z : Type} [Fintype Y] [Fintype Z] (outMap : Matrix Y X ℂ) (inMap : Matrix X Z ℂ) :
    letI := u.finΛ
    letI := u.decΛ
    (∀ i, ∀ a ∈ Finset.range (2*n+1),
      ∀ j ∈ (Q484.Smooth.digitLetters m (d i a)).map (encode i),
        ∃ P rect : Matrix (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N))
          (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)) ℂ,
          u.R * u.data.1 (code false j) * u.C - u.R * u.data.1 (code true j) * u.C = P + rect ∧
          (P.rank + rect.rank) * N ≤ loss i * N) →
    ∃ digitsOf : Fin s → ℤ → List (Bool ⊕ (Register × Shift)),
      (∀ i t, ∀ j ∈ digitsOf i t, ∃ l, Q484.Smooth.boundedLetter m l ∧ encode i l = j) ∧
      (∀ i t, (2 : ℤ)^(r i) * n < |t| → digitsOf i t = []) ∧
      (∀ i, ∀ a ∈ Finset.range (2*n+1),
        digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a) =
          (Q484.Smooth.digitLetters m (d i a)).map (encode i) ∧
        (digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)).length = k * (3 * 2^k)) ∧
      let p := List.ofFn (fun j : Fin s => j.rev)
      let word := fun (i : Fin s) (a : ℕ) => digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)
      let T := fun j => u.R * u.data.1 j * u.C
      let original := fun i => left i (z i) * right i (z i)
      let padded := fun i => Q484.Tensor.embedCols (Fin.castLEEmb (hwidth i)) (left i (z i)) *
        Q484.Tensor.embedRows (Fin.castLEEmb (hwidth i)) (right i (z i))
      ∀ choice : Fin p.length → Option (↥(Finset.range (2*n+1))),
        let carried := fun (corr : Fin s → Matrix X X ℂ) (b : Bool) => (List.ofFn (fun j =>
          (choice j).elim (1 : ℂ) (fun l => weight (p.get j) (z (p.get j)) l.val) •
          (choice j).elim (u.R * corr (p.get j) * u.C)
            (fun l => (((word (p.get j) l.val).map (code b)).map T).prod))).prod
        let cost := fun j : Fin p.length => (choice j).elim (0 : ℕ)
          (fun l => (word (p.get j) l.val).length * loss (p.get j))
        (∀ b, carried padded b = carried original b) ∧
        (outMap * (u.C * carried original false * u.R) * inMap -
         outMap * (u.C * carried original true * u.R) * inMap).rank ≤ (List.ofFn cost).sum := by
  letI := u.finΛ
  letI := u.decΛ
  intro h
  obtain ⟨digitsOf, bounded, _, freq, outside⟩ :=
    Q484.Unnumbered20.earlyN5ExtendDigits35 m k n hm r hs d hd encode
  refine ⟨digitsOf, bounded, outside, ?_, ?_⟩
  · intro i a ha
    refine ⟨freq i a ha, ?_⟩
    rw [freq i a ha, List.length_map]
    exact Q484.Smooth.digitLetters_length m _
  · exact recovery104RoundedChoice u box basis n d encode code r digitsOf freq z weight
      width hwidth left right loss outMap inMap h

end Q484.Compression.BoxInputs
