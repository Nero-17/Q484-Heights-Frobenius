import Q484.Compression.Diagonal
import Q484.Compression.Projection

namespace Q484.Compression

theorem earlyN5CopiedReadout58 {P X Y E H L : Type}
    [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] [Fintype H]
    (i : Matrix Y (P × X) ℂ) (p : Matrix (P × X) Y ℂ) (hp : p * i = 1)
    (B M : L → Matrix (P × X) (P × X) ℂ) (Z : L → Matrix Y Y ℂ)
    (terms : List (ℂ × List L)) (C : Matrix (P × X) (P × X) ℂ) (D : Matrix Y Y ℂ)
    (out : Matrix E Y ℂ) (input : Matrix Y H ℂ)
    (N k : ℕ) [NeZero N] (b : L → Fin k → ℤ) (cost : L → ℕ)
    (physical : ∀ l, (B l - M l).rank ≤
      Fintype.card P * (Fintype.card X * ∑ j, (b l j).natAbs) / N)
    (grid : ∀ l, (i * M l * p - Z l).rank ≤ cost l) :
    (out * (i * (Q484.Compression.station B terms + C) * p) * input -
      out * (Q484.Compression.station Z terms + D) * input).rank ≤
      ((terms.map fun t => if t.2.isEmpty then Fintype.card Y - Fintype.card (P × X) else 0).sum +
        (terms.map fun t => (t.2.map fun l =>
          Fintype.card P * (Fintype.card X * ∑ j, (b l j).natAbs) / N + cost l).sum).sum) +
      (i * C * p - D).rank := by
  have single (l : L) : (i * B l * p - Z l).rank ≤
      Fintype.card P * (Fintype.card X * ∑ j, (b l j).natAbs) / N + cost l := by
    rw [← sub_add_sub_cancel (i * B l * p) (i * M l * p) (Z l)]
    refine (Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add ?_ (grid l))
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans (physical l))
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
  rw [Matrix.mul_add, Matrix.add_mul, add_sub_add_comm]
  refine (Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add ?_ le_rfl)
  rw [← rank_projection_sub_one i p hp]
  exact diagonal_station_rank i p hp B Z
    (fun l => Fintype.card P * (Fintype.card X * ∑ j, (b l j).natAbs) / N + cost l)
    single terms

end Q484.Compression
