import Q484.Local.RankMinor

namespace Q484.Rank

open Matrix Module

theorem earlyN2Minor25 {K R : Type*} [Field K] [Fintype R] {n : ℕ}
    (A : Matrix R (Fin n) K) (h : LinearIndependent K A.col) :
    ∃ r : Fin n → R, (A.submatrix r id).det ≠ 0 := by
  have hr : A.transpose.rank = n := by
    rw [Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols,
      finrank_span_eq_card h, Fintype.card_fin]
  obtain ⟨r, hi⟩ := Q484.Local.select_independent_columns A.transpose n hr
  refine ⟨r, ?_⟩
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.linearIndependent_row_iff_isUnit.mp
  exact hi

theorem earlyN2SelectedMinor25 {K R C : Type*} [Field K] [Fintype R]
    (A : Matrix R C K) (rankΓ : ℕ)
    (c : Fin (min (Fintype.card R) rankΓ) → C)
    (h : LinearIndependent K (A.col ∘ c)) :
    ∃ r : Fin (min (Fintype.card R) rankΓ) → R, (A.submatrix r c).det ≠ 0 := by
  exact earlyN2Minor25 (A.submatrix id c) h

end Q484.Rank
