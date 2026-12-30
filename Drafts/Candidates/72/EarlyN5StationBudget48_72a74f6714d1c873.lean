import Q484.Compression.Diagonal

namespace Q484.Compression

theorem earlyN5StationBudget48 {X L : Type} [Fintype X] [DecidableEq X] (s k : ℕ)
    (B M : Fin s → L → Matrix X X ℂ) (C D : Fin s → Matrix X X ℂ)
    (terms : Fin s → List (ℂ × List L)) (R : ℝ) (hR : 1 ≤ R)
    (correction : Fin s → ℝ) (loss : Fin s → L → ℝ)
    (hc : ∀ j, ((C j - D j).rank : ℝ) ≤ correction j * (Fintype.card X : ℝ))
    (hl : ∀ j l, ((B j l - M j l).rank : ℝ) ≤ loss j l * (Fintype.card X : ℝ))
    (hn : ∀ j, ((terms j).length : ℝ) ≤ 3 * R)
    (hw : ∀ j, ∀ t ∈ terms j, t.2.length ≤ k * (3 * 2^k))
    (hu : ∀ j l, loss j l ≤ 1 / R^18) :
    ∀ j, (((Q484.Compression.station (B j) (terms j) + C j) -
      (Q484.Compression.station (M j) (terms j) + D j)).rank : ℝ) ≤
      (correction j + 3 * R * ((k * (3 * 2^k) : ℕ) * (1 / R^18 : ℝ))) *
        (Fintype.card X : ℝ) := by
  intro j
  let cost := fun l => (B j l - M j l).rank
  have hpos : 0 ≤ R := zero_le_one.trans hR
  have single (v : List L) :
      ((v.map cost).sum : ℝ) ≤ (v.length : ℝ) * (1 / R^18) * (Fintype.card X : ℝ) := by
    induction v with
    | nil => simp
    | cons a v ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [add_mul, one_mul, add_mul, add_comm (_ * _ * (Fintype.card X : ℝ))]
      exact add_le_add ((hl j a).trans (mul_le_mul_of_nonneg_right (hu j a) (by positivity))) ih
  have many (ts : List (ℂ × List L)) (ht : ∀ t ∈ ts, t.2.length ≤ k * (3 * 2^k)) :
      (((ts.map fun t => (t.2.map cost).sum).sum : ℕ) : ℝ) ≤
        (ts.length : ℝ) * (((k * (3 * 2^k) : ℕ) : ℝ) * (1 / R^18)) * (Fintype.card X : ℝ) := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [add_mul, one_mul, add_mul, add_comm (_ * _ * (Fintype.card X : ℝ))]
      refine add_le_add ((single t.2).trans ?_) (ih (fun u hu' => ht u (List.mem_cons_of_mem _ hu')))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (ht t (List.mem_cons_self ..))) (by positivity)) (by positivity)
  rw [add_sub_add_comm, add_comm (station (B j) (terms j) - _), add_mul]
  refine le_trans (Nat.cast_le.mpr (Q484.Tensor.rankSumBound _ _)) ?_
  rw [Nat.cast_add]
  refine add_le_add (hc j) ?_
  refine le_trans (Nat.cast_le.mpr (station_rank (B j) (M j) cost (fun _ => le_rfl) (terms j))) ?_
  exact (many (terms j) (hw j)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hn j) (by positivity)) (by positivity))

end Q484.Compression
