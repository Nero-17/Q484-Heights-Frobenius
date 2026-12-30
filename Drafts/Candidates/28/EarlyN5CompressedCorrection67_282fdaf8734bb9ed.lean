import Q484.Compression.Diagonal
import Q484.Compression.Projection

namespace Q484.Compression

theorem earlyN5CompressedCorrection67 {X Y E H L : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (i : Matrix Y X ℂ) (p : Matrix X Y ℂ) (hp : p * i = 1)
    (B : L → Matrix X X ℂ) (Z : L → Matrix Y Y ℂ)
    (terms : List (ℂ × List L)) (C : Matrix X X ℂ) (D : Matrix Y Y ℂ)
    (out : Matrix E X ℂ) (input : Matrix X H ℂ)
    (r : L → ℕ) (bound : ∀ l, (i * B l * p - Z l).rank ≤ r l) :
    (out * (station B terms + C) * input -
      (out * p) * (station Z terms + D) * (i * input)).rank ≤
      (terms.map fun t => (t.2.map r).sum).sum + (C - p * D * i).rank := by
  have word (w : List L) :
      p * (w.map fun l => i * B l * p).prod = (w.map B).prod * p := by
    induction w with
    | nil => simp
    | cons l w ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hp,
        Matrix.one_mul, Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have transport (ts : List (ℂ × List L)) :
      p * station (fun l => i * B l * p) ts = station B ts * p := by
    unfold station
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, word, ih]
  have contraction : p * station (fun l => i * B l * p) terms * i = station B terms := by
    rw [transport, Matrix.mul_assoc, hp, Matrix.mul_one]
  have hread : (out * p) * (station Z terms + D) * (i * input) =
      out * (p * station Z terms * i + p * D * i) * input := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [hread, ← Matrix.sub_mul, ← Matrix.mul_sub, add_sub_add_comm]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
    ((Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add ?_ le_rfl)))
  rw [← contraction, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
    (station_rank _ _ r bound terms))

end Q484.Compression
