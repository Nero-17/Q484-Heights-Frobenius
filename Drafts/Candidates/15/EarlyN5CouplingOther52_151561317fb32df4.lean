import Q484.Corners.PhysicalCoupling

namespace Q484.Compression
open scoped Classical
set_option synthInstance.maxSize 4096

theorem earlyN5CouplingOther52 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W I Register Shift : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] [Fintype I]
    (u : Q484.Compression.GlobalInputs Ξ X D κ W k m J d₀ N full q)
    (axis : I ≃ X) (count : ℕ) (R : ℝ)
    (tag : Fin count → Bool → Ξ) (mask : Fin count → Bool → Finset (Fin k))
    (htag : ∀ j b, u.letter (tag j b) = .inr (mask j b))
    (old fresh : Fin count → Bool → Matrix X X ℂ)
    (A B : Fin count → (Bool ⊕ (Register × Shift)) → Matrix I I ℂ)
    (actual : ∀ j b, (A j (.inl b)).reindex axis axis =
      u.U₀ (tag j b) + fresh j b - old j b)
    (ideal : ∀ j b, (B j (.inl b)).reindex axis axis = fresh j b)
    (physical : ∀ j b, u.letter (tag j b) = .inr (mask j b) →
      ((old j b - u.U₀ (tag j b)).rank : ℝ) ≤ (1 / R^18) * (Fintype.card X : ℝ)) :
    ∀ j l, ¬ Sum.elim (fun _ : Bool => False) (fun _ : Register × Shift => True) l →
      ((A j l - B j l).rank : ℝ) ≤ (1 / R^18) * (Fintype.card I : ℝ) := by
  intro j l h
  cases l with
  | inr r => exact (h trivial).elim
  | inl b =>
    have eq : (A j (.inl b) - B j (.inl b)).reindex axis axis =
        -(old j b - u.U₀ (tag j b)) := by
      change (A j (.inl b)).reindex axis axis - (B j (.inl b)).reindex axis axis = _
      rw [actual, ideal]
      abel
    have neg (Z : Matrix X X ℂ) : (-Z).rank ≤ Z.rank := by
      simpa only [neg_mul, one_mul] using Matrix.rank_mul_le_right (-(1 : Matrix X X ℂ)) Z
    rw [← Matrix.rank_reindex axis axis (A j (.inl b) - B j (.inl b)), eq,
      Fintype.card_congr axis]
    exact ((Nat.cast_le (α := ℝ)).mpr (neg (old j b - u.U₀ (tag j b)))).trans (physical j b (htag j b))

end Q484.Compression
