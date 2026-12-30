import EarlyN5FiniteLeg110

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5OccurrenceColumns122 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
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
        (Finset.univ.filter (fun y =>
          (u.R * (u.data.1 (code false j) - u.data.1 (code true j)) * u.C).col y ≠ 0)).card ≤ loss i) →
    ∀ i, ∀ a ∈ Finset.range (2*n+1),
      ∀ j ∈ (Q484.Smooth.digitLetters m (d i a)).map (encode i),
        (u.data.1 (code false j) - u.data.1 (code true j)).rank ≤ loss i := by
  letI := u.finΛ
  letI := u.decΛ
  intro h i a ha j hj
  let A := u.data.1 (code false j) - u.data.1 (code true j)
  have back : u.C * (u.R * A * u.C) * u.R = A := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, u.hcr, Matrix.one_mul,
      Matrix.mul_assoc, u.hcr, Matrix.mul_one]
  refine le_trans ?_ (h i a ha j hj)
  calc
    A.rank = (u.C * (u.R * A * u.C) * u.R).rank := congrArg Matrix.rank back.symm
    _ ≤ (u.R * A * u.C).rank :=
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    _ = (u.R * A * u.C).transpose.rank := (Matrix.rank_transpose _).symm
    _ ≤ _ := by
      apply Matrix.rank_le_card_of_support_subset
      intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩

end Q484.Compression.BoxInputs
