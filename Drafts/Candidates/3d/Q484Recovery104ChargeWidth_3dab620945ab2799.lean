import Q484Recovery104ImageBasis
import Q484Recovery104SymbolWidth
import Q484.Tensor.Rank

namespace Q484.Tensor

theorem recovery104ChargeWidth {X K : Type} [Fintype X] [DecidableEq X] [Field K]
    {s : ℕ} (correction : Fin s × Bool → Matrix X X ℂ)
    (pieces : Fin s × Bool → List (Matrix X X ℂ))
    (hpieces : ∀ t, correction t = (pieces t).sum)
    (relative : ℝ)
    (hcharge : ∀ t, (((pieces t).map (fun M => M.rank)).sum : ℝ) ≤
      relative * (Fintype.card X : ℝ)) :
    ∃ basis : ∀ t, Module.Basis (Fin (correction t).rank) ℂ
        (LinearMap.range (correction t).mulVecLin),
      (∀ t, Orthonormal ℂ (fun j =>
        (WithLp.toLp 2 ((basis t j).val) : EuclideanSpace ℂ X))) ∧
      (∀ t, (correction t).rank ≤ ⌊relative * (Fintype.card X : ℝ)⌋₊) ∧
      ∀ (left : ∀ t, Matrix X (Fin (correction t).rank) K)
        (right : ∀ t, Matrix (Fin (correction t).rank) X K) (z : Fin s → Bool),
        ∃ hw : ∀ i, (correction (i, z i)).rank ≤ ⌊relative * (Fintype.card X : ℝ)⌋₊,
          ∀ i (τ : K →+* ℂ),
            embedCols (Fin.castLEEmb (hw i)) ((left (i, z i)).map τ) *
              embedRows (Fin.castLEEmb (hw i)) ((right (i, z i)).map τ) =
                (left (i, z i) * right (i, z i)).map τ ∧
            ((left (i, z i) * right (i, z i)).map τ).rank ≤ (correction (i, z i)).rank := by
  have hs : ∀ l : List (Matrix X X ℂ), l.sum.rank ≤ (l.map (fun M => M.rank)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.sum_cons, List.map_cons]
      exact (rankSumBound _ _).trans (Nat.add_le_add le_rfl ih)
  have hb (t : Fin s × Bool) : ((correction t).rank : ℝ) ≤ relative * (Fintype.card X : ℝ) := by
    rw [hpieces t]
    exact (Nat.cast_le.mpr (hs (pieces t))).trans (hcharge t)
  obtain ⟨basis, orth⟩ := recovery104ImageBasis correction
  refine ⟨basis, orth, fun t => Nat.le_floor (hb t), ?_⟩
  intro left right z
  obtain ⟨hw, h⟩ := recovery104SymbolWidth z (fun i b => correction (i, b))
    (fun i b => (correction (i, b)).rank) (fun i => basis (i, z i))
    relative (fun i => hb (i, z i)) (fun i b => left (i, b)) (fun i b => right (i, b))
  exact ⟨hw, fun i => (h i).2⟩

end Q484.Tensor
