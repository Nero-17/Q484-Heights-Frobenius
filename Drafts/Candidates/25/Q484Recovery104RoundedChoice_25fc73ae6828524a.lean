import Q484Recovery104FixedWidth
import Q484Recovery104FixedSample
import EarlyN5OccurrenceRank123

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem recovery104RoundedChoice {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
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
    (r : Fin s → ℕ) (digitsOf : Fin s → ℤ → List (Bool ⊕ (Register × Shift)))
    (hfreq : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a) =
        (Q484.Smooth.digitLetters m (d i a)).map (encode i))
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
  intro h p word T original padded choice carried cost
  have eq : padded = original := funext (Q484.Tensor.recovery104FixedWidth
    (fun i => width i (z i)) hwidth (fun i => left i (z i)) (fun i => right i (z i)))
  refine ⟨fun b => congrArg (fun c => carried c b) eq, ?_⟩
  have bound := recovery104FixedSample u box basis n d encode code
    (fun i => weight i (z i))
    (fun i => Q484.Tensor.embedCols (Fin.castLEEmb (hwidth i)) (left i (z i)))
    (fun i => Q484.Tensor.embedRows (Fin.castLEEmb (hwidth i)) (right i (z i)))
    loss (earlyN5OccurrenceRank123 u n d encode code loss h) outMap inMap choice
  have words : (fun (i : Fin s) (a : ↥(Finset.range (2*n+1))) => word i a.val) =
      (fun i a => (Q484.Smooth.digitLetters m (d i a.val)).map (encode i)) :=
    funext fun i => funext fun a => hfreq i a.val a.property
  change (outMap * (u.C * carried original false * u.R) * inMap -
    outMap * (u.C * carried original true * u.R) * inMap).rank ≤ (List.ofFn cost).sum
  rw [← eq]
  have hw (i : Fin s) (a : ↥(Finset.range (2*n+1))) :
      word i a.val = (Q484.Smooth.digitLetters m (d i a.val)).map (encode i) :=
    congrFun (congrFun words i) a
  simp only [carried, cost, hw]
  exact bound

end Q484.Compression.BoxInputs
