import EarlyN5FiniteLeg110

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5OccurrenceRank123 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    {L : Type} {s : ℕ} (n : ℕ) (d : Fin s → ℕ → Fin k → ℤ)
    (encode : Fin s → ((Fin k → ℤ) ⊕ Finset (Fin k)) → L)
    (code : Bool → L → Ξ) (loss : Fin s → ℕ) :
    letI := u.finΛ
    letI := u.decΛ
    (∀ i, ∀ a ∈ Finset.range (2*n+1),
      ∀ j ∈ (Q484.Smooth.digitLetters m (d i a)).map (encode i),
        ∃ P rect : Matrix (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N))
          (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)) ℂ,
          u.R * u.data.1 (code false j) * u.C - u.R * u.data.1 (code true j) * u.C = P + rect ∧
          (P.rank + rect.rank) * N ≤ loss i * N) →
    ∀ i, ∀ a ∈ Finset.range (2*n+1),
      ∀ j ∈ (Q484.Smooth.digitLetters m (d i a)).map (encode i),
        (u.data.1 (code false j) - u.data.1 (code true j)).rank ≤ loss i := by
  letI := u.finΛ
  letI := u.decΛ
  intro h i a ha j hj
  obtain ⟨P, rect, he, hcost⟩ := h i a ha j hj
  let A := u.data.1 (code false j) - u.data.1 (code true j)
  have hp : u.R * A * u.C = P + rect := by
    unfold A
    rw [Matrix.mul_sub, Matrix.sub_mul, he]
  have back : u.C * (u.R * A * u.C) * u.R = A := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, u.hcr, Matrix.one_mul,
      Matrix.mul_assoc, u.hcr, Matrix.mul_one]
  have hr : A.rank = (u.R * A * u.C).rank := by
    apply le_antisymm
    · calc
        A.rank = (u.C * (u.R * A * u.C) * u.R).rank := congrArg Matrix.rank back.symm
        _ ≤ _ := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  change A.rank ≤ loss i
  rw [hr, hp]
  exact (Q484.Tensor.rankSumBound P rect).trans
    (Nat.le_of_mul_le_mul_right hcost (NeZero.pos N))

end Q484.Compression.BoxInputs
