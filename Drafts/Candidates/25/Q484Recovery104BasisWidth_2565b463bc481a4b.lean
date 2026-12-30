import Q484.Tensor.UniformEmbed

namespace Q484.Tensor

theorem recovery104BasisWidth {X J K : Type} [Fintype X] [DecidableEq X]
    [Fintype J] [Field K] (original : Matrix X X ℂ)
    (basis : Module.Basis J ℂ (LinearMap.range original.mulVecLin))
    (relative : ℝ)
    (budget : (original.rank : ℝ) ≤ relative * (Fintype.card X : ℝ))
    (left : Matrix X J K) (right : Matrix J X K) :
    Fintype.card J = original.rank ∧
    Fintype.card J ≤ ⌊relative * (Fintype.card X : ℝ)⌋₊ ∧
    ∃ e : J ↪ Fin ⌊relative * (Fintype.card X : ℝ)⌋₊,
      ∀ τ : K →+* ℂ,
        embedCols e (left.map τ) * embedRows e (right.map τ) = (left * right).map τ ∧
        ((left * right).map τ).rank ≤ original.rank := by
  have hj : Fintype.card J = original.rank :=
    (Module.finrank_eq_card_basis basis).symm
  have hw : Fintype.card J ≤ ⌊relative * (Fintype.card X : ℝ)⌋₊ :=
    hj.le.trans (Nat.le_floor budget)
  refine ⟨hj, hw, (Fintype.equivFin J).toEmbedding.trans (Fin.castLEEmb hw), ?_⟩
  intro τ
  have hm : (left * right).map τ = left.map τ * right.map τ := by
    ext x y
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  rw [hm]
  exact ⟨embed_mul _ _ _, (Matrix.rank_mul_le_left _ _).trans
    ((left.map τ).rank_le_card_width.trans hj.le)⟩

end Q484.Tensor
