import EarlyN5SampleCost119
import EarlyN5OccurrenceRank123

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5OccurrenceCost124 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    {L : Type} {s : ℕ} (n : ℕ) (r : Fin s → ℕ) (d : Fin s → ℕ → Fin k → ℤ)
    (encode : Fin s → ((Fin k → ℤ) ⊕ Finset (Fin k)) → L)
    (digitsOf : Fin s → ℤ → List L)
    (hfreq : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a) =
        (Q484.Smooth.digitLetters m (d i a)).map (encode i))
    (code : Bool → L → Ξ) (correction : Bool → Fin s → Matrix X X ℂ) (loss : Fin s → ℕ) :
    letI := u.finΛ
    letI := u.decΛ
    (∀ i, ∀ a ∈ Finset.range (2*n+1),
      ∀ j ∈ (Q484.Smooth.digitLetters m (d i a)).map (encode i),
        ∃ P rect : Matrix (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N))
          (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)) ℂ,
          u.R * u.data.1 (code false j) * u.C - u.R * u.data.1 (code true j) * u.C = P + rect ∧
          (P.rank + rect.rank) * N ≤ loss i * N) →
    let terms := fun _ : Fin s => Finset.range (2*n+1)
    let word := fun (i : Fin s) (a : ℕ) => digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)
    let p := List.ofFn (fun j : Fin s => j.rev)
    let cost := fun i => (correction false i - correction true i).rank +
      ∑ a ∈ terms i, ((word i a).map (fun j =>
        (u.data.1 (code false j) - u.data.1 (code true j)).rank)).sum
    (p.map cost).sum ≤ (p.map (fun i => (correction false i - correction true i).rank +
      (2*n+1) * (k * (3 * 2^k) * loss i))).sum := by
  letI := u.finΛ
  letI := u.decΛ
  intro h
  exact earlyN5SampleCost119 m n r d encode digitsOf hfreq u.data.1 code correction loss
    (earlyN5OccurrenceRank123 u n d encode code loss h)

end Q484.Compression.BoxInputs
