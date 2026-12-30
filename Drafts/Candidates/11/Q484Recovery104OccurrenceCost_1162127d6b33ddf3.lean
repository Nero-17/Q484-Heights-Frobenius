import Q484Recovery104SelectedCost
import EarlyN5OccurrenceRank123

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem recovery104OccurrenceCost {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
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
    (weight : Fin s → ℕ → ℂ) (correction : Bool → Fin s → Matrix X X ℂ)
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
    let p := List.ofFn (fun j : Fin s => j.rev)
    let word := fun i a => (Q484.Smooth.digitLetters m (d i a)).map (encode i)
    let T := fun j => u.R * u.data.1 j * u.C
    ∀ choice : Fin p.length → Option (↥(Finset.range (2*n+1))),
      let carried := fun b => (List.ofFn (fun j =>
        (choice j).elim (1 : ℂ) (fun l => weight (p.get j) l.val) •
        (choice j).elim (u.R * correction b (p.get j) * u.C)
          (fun l => (((word (p.get j) l.val).map (code b)).map T).prod))).prod
      let cost := fun j : Fin p.length =>
        (choice j).elim (correction false (p.get j) - correction true (p.get j)).rank
          (fun l => (word (p.get j) l.val).length * loss (p.get j))
      (outMap * (u.C * carried false * u.R) * inMap -
       outMap * (u.C * carried true * u.R) * inMap).rank ≤ (List.ofFn cost).sum := by
  letI := u.finΛ
  letI := u.decΛ
  intro h
  exact recovery104SelectedCost u box basis n d encode code weight correction loss
    (earlyN5OccurrenceRank123 u n d encode code loss h) outMap inMap

end Q484.Compression.BoxInputs
