import Q484.Compression.Diagonal
import Q484.Compression.Projection
import Q484.Compression.Faces

namespace Q484.Compression

theorem earlyN5PaddedReadout57 {X Y E H L ι : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [Fintype H] [Fintype ι] [DecidableEq ι]
    (i : Matrix Y X ℂ) (p : Matrix X Y ℂ) (hp : p * i = 1)
    (B : L → Matrix X X ℂ) (M : L → Matrix Y Y ℂ)
    (terms : List (ℂ × List L)) (C : Matrix X X ℂ) (D : Matrix Y Y ℂ)
    (out : Matrix E Y ℂ) (input : Matrix Y H ℂ)
    (n : ι → ℕ) (hn : ∀ j, 0 < n j) (r : ℕ) (δ : L → ι → ℤ)
    (fullCost copies : L → ℕ)
    (bound : ∀ l, (i * B l * p - M l).rank ≤
      fullCost l + copies l * (paddedExceptions n (δ l) r).card) :
    (out * (i * (station B terms + C) * p) * input -
      out * (station M terms + D) * input).rank ≤
      ((terms.map fun t => if t.2.isEmpty then Fintype.card Y - Fintype.card X else 0).sum +
        (terms.map fun t => (t.2.map fun l => fullCost l + copies l *
          (Fintype.card (faceBox n) + r * ∑ j,
            ((δ l j).natAbs * Fintype.card (faceBox n) / n j))).sum).sum) +
      (i * C * p - D).rank := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
  rw [Matrix.mul_add, Matrix.add_mul, add_sub_add_comm]
  refine (Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add ?_ le_rfl)
  rw [← rank_projection_sub_one i p hp]
  exact diagonal_station_rank i p hp B M
    (fun l => fullCost l + copies l * (Fintype.card (faceBox n) +
      r * ∑ j, ((δ l j).natAbs * Fintype.card (faceBox n) / n j)))
    (fun l => (bound l).trans (Nat.add_le_add le_rfl
      (Nat.mul_le_mul_left _ (padded_face_count n (δ l) r hn)))) terms

end Q484.Compression
