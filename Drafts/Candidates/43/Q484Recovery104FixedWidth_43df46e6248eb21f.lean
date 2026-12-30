import Q484.Tensor.UniformEmbed

namespace Q484.Tensor

theorem recovery104FixedWidth {X : Type} {s ρ : ℕ}
    (width : Fin s → ℕ) (hwidth : ∀ i, width i ≤ ρ)
    (left : ∀ i, Matrix X (Fin (width i)) ℂ)
    (right : ∀ i, Matrix (Fin (width i)) X ℂ) :
    ∀ i, embedCols (Fin.castLEEmb (hwidth i)) (left i) *
      embedRows (Fin.castLEEmb (hwidth i)) (right i) = left i * right i := by
  intro i
  exact embed_mul (Fin.castLEEmb (hwidth i)) (right i) (left i)

theorem recovery104RoundedWidth {X K : Type} [Fintype X] [DecidableEq X] [Field K]
    {s ρ : ℕ} (original : Fin s → Matrix X X ℂ)
    (hr : ∀ i, (original i).rank ≤ ρ)
    (left : ∀ i, Matrix X (Fin (original i).rank) K)
    (right : ∀ i, Matrix (Fin (original i).rank) X K)
    (τ : K →+* ℂ) :
    ∀ i, embedCols (Fin.castLEEmb (hr i)) ((left i).map τ) *
      embedRows (Fin.castLEEmb (hr i)) ((right i).map τ) = (left i * right i).map τ ∧
      ((left i * right i).map τ).rank ≤ (original i).rank ∧ (original i).rank ≤ ρ := by
  intro i
  have h : (left i * right i).map τ = (left i).map τ * (right i).map τ := by
    ext x y
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  rw [h]
  refine ⟨recovery104FixedWidth (fun j => (original j).rank) hr
    (fun j => (left j).map τ) (fun j => (right j).map τ) i, ?_, hr i⟩
  exact (Matrix.rank_mul_le_left _ _).trans
    (((left i).map τ).rank_le_card_width.trans (Fintype.card_fin _).le)

end Q484.Tensor
