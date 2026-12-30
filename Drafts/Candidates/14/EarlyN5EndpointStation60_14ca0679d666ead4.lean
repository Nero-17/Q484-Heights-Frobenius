import Q484.Compression.Diagonal
import Q484.Compression.Projection

namespace Q484.Compression
set_option maxHeartbeats 3000000

theorem earlyN5EndpointStation60 {P X Y E H L : Type}
    [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] [Fintype H]
    (i : Matrix Y (P × X) ℂ) (p : Matrix (P × X) Y ℂ) (hp : p * i = 1)
    (B : L → Matrix (P × X) (P × X) ℂ) (Z : L → Matrix Y Y ℂ)
    (terms : List (ℂ × List L)) (C : Matrix (P × X) (P × X) ℂ) (D : Matrix Y Y ℂ)
    (out : Matrix E Y ℂ) (input : Matrix Y H ℂ)
    (r : L → ℕ) (bound : ∀ l, (i * B l * p - Z l).rank ≤ r l) :
    let pad := i * station B terms * p - station (fun l => i * B l * p) terms
    let delta := out * (i * (station B terms + C) * p) * input -
      out * (station Z terms + D) * input
    let charge := (terms.map fun t => (t.2.map r).sum).sum
    ((out * (i * p) = out ∨ (i * p) * input = input) →
      out * pad * input = 0 ∧ delta.rank ≤ charge + (i * C * p - D).rank) ∧
    delta.rank ≤ ((terms.map fun t => if t.2.isEmpty then
      Fintype.card Y - Fintype.card (P × X) else 0).sum + charge) +
      (i * C * p - D).rank := by
  intro pad delta charge
  have proj : out * (i * p) = out ∨ (i * p) * input = input → out * pad * input = 0 := by
    intro h
    have word (w : List L) :
        p * (w.map fun l => i * B l * p).prod = (w.map B).prod * p := by
      induction w with
      | nil => simp
      | cons l w ih =>
        simp only [List.map_cons, List.prod_cons]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hp,
          Matrix.one_mul, Matrix.mul_assoc, ih, Matrix.mul_assoc]
    dsimp only [pad, station]
    induction terms with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.add_mul,
        add_sub_add_comm, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
      rw [ih, add_zero]
      rcases t with ⟨c,w⟩
      cases w with
      | nil =>
        simp only [List.map_nil, List.prod_nil, Matrix.mul_one]
        rcases h with h | h
        · rw [Matrix.mul_sub, h, Matrix.mul_one, sub_self]
          simp
        · rw [Matrix.mul_assoc, Matrix.sub_mul, h, Matrix.one_mul, sub_self]
          simp
      | cons l w =>
        simp only [List.map_cons, List.prod_cons]
        rw [Matrix.mul_assoc (i * B l) p, word]
        simp [Matrix.mul_assoc]
  have reduce (A : Matrix Y Y ℂ) : (out * A * input).rank ≤ A.rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  constructor
  · intro h
    have hz := proj h
    refine ⟨hz, ?_⟩
    dsimp only [delta]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul,
      add_sub_add_comm, ← sub_add_sub_cancel (i * station B terms * p)
        (station (fun l => i * B l * p) terms) (station Z terms), add_assoc,
      Matrix.mul_add, Matrix.add_mul, hz, zero_add]
    exact (reduce _).trans ((Q484.Tensor.rankSumBound _ _).trans
      (Nat.add_le_add (station_rank _ _ r bound terms) le_rfl))
  · dsimp only [delta]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul,
      add_sub_add_comm, ← rank_projection_sub_one i p hp]
    exact (reduce _).trans ((Q484.Tensor.rankSumBound _ _).trans
      (Nat.add_le_add (diagonal_station_rank i p hp B Z r bound terms) le_rfl))

end Q484.Compression
