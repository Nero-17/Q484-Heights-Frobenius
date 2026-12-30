import Q484.Tensor.UniformEmbed

namespace Q484.Tensor

theorem recovery104ZeroWidth {X K : Type} [Fintype X] [DecidableEq X] [Field K]
    {s : ℕ} (correction : (Fin s × Bool) → Matrix X X ℂ)
    (v : (Fin s × Bool) → ℕ → K)
    (A : ∀ i, Matrix X (Fin (correction i).rank) K)
    (B : ∀ i, Matrix (Fin (correction i).rank) X K)
    (i : Fin s × Bool) (hzero : (correction i).rank = 0)
    (ρ : ℕ) (τ : K →+* ℂ) :
    let h : (correction i).rank ≤ ρ := hzero.le.trans (Nat.zero_le ρ)
    A i * B i = 0 ∧ ((A i * B i).map τ) = 0 ∧
      embedCols (Fin.castLEEmb h) ((A i).map τ) *
        embedRows (Fin.castLEEmb h) ((B i).map τ) = 0 ∧
      ∀ (terms : Finset ℕ) (words : ℕ → Matrix X X ℂ),
        (A i * B i).map τ + ∑ a ∈ terms, τ (v i a) • words a =
          ∑ a ∈ terms, τ (v i a) • words a := by
  intro h
  letI : IsEmpty (Fin (correction i).rank) :=
    ⟨fun j => Nat.not_lt_zero j.val (j.isLt.trans_le hzero.le)⟩
  have hab : A i * B i = 0 := by
    ext x y
    simp [Matrix.mul_apply]
  have hm : (A i * B i).map τ = 0 := by
    rw [hab]
    ext x y
    simp
  refine ⟨hab, hm, ?_, ?_⟩
  · rw [embed_mul]
    ext x y
    simp [Matrix.mul_apply]
  · intro terms words
    rw [hm, zero_add]

end Q484.Tensor
