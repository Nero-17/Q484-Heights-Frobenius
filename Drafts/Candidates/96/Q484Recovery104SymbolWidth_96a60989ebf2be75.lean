import Q484Recovery104FixedWidth

namespace Q484.Tensor

theorem recovery104SymbolWidth {X K : Type} [Fintype X] [DecidableEq X] [Field K]
    {s : ℕ} (z : Fin s → Bool)
    (original : Fin s → Bool → Matrix X X ℂ)
    (width : Fin s → Bool → ℕ)
    (basis : ∀ i, Module.Basis (Fin (width i (z i))) ℂ
      (LinearMap.range (original i (z i)).mulVecLin))
    (relative : ℝ)
    (budget : ∀ i, ((original i (z i)).rank : ℝ) ≤ relative * (Fintype.card X : ℝ))
    (left : ∀ i b, Matrix X (Fin (width i b)) K)
    (right : ∀ i b, Matrix (Fin (width i b)) X K) :
    ∃ hwidth : ∀ i, width i (z i) ≤ ⌊relative * (Fintype.card X : ℝ)⌋₊,
      ∀ i, width i (z i) = (original i (z i)).rank ∧
        ∀ τ : K →+* ℂ,
          embedCols (Fin.castLEEmb (hwidth i)) ((left i (z i)).map τ) *
            embedRows (Fin.castLEEmb (hwidth i)) ((right i (z i)).map τ) =
              (left i (z i) * right i (z i)).map τ ∧
          ((left i (z i) * right i (z i)).map τ).rank ≤ (original i (z i)).rank := by
  have heq (i : Fin s) : width i (z i) = (original i (z i)).rank :=
    (Fintype.card_fin _).symm.trans (Module.finrank_eq_card_basis (basis i)).symm
  have hw (i : Fin s) : width i (z i) ≤ ⌊relative * (Fintype.card X : ℝ)⌋₊ :=
    (heq i).le.trans (Nat.le_floor (budget i))
  refine ⟨hw, ?_⟩
  intro i
  refine ⟨heq i, ?_⟩
  intro τ
  have hm : (left i (z i) * right i (z i)).map τ =
      (left i (z i)).map τ * (right i (z i)).map τ := by
    ext x y
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  rw [hm]
  refine ⟨recovery104FixedWidth (fun j => width j (z j)) hw
    (fun j => (left j (z j)).map τ) (fun j => (right j (z j)).map τ) i, ?_⟩
  exact (Matrix.rank_mul_le_left _ _).trans
    (((left i (z i)).map τ).rank_le_card_width.trans
      ((Fintype.card_fin _).le.trans (heq i).le))

end Q484.Tensor
