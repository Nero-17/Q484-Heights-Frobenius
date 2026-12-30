import Q484.Local.RankMinor

namespace Q484.Rank

open Matrix Module

theorem earlyN2Select25 {K R C : Type*} [Field K] [Fintype R] [Fintype C]
    (A : Matrix R C K) (rankΓ : ℕ)
    (h : min (Fintype.card R) rankΓ ≤ A.rank) :
    ∃ (c : Fin (min (Fintype.card R) rankΓ) → C)
      (r : Fin (min (Fintype.card R) rankΓ) → R),
      LinearIndependent K (A.col ∘ c) ∧ (A.submatrix r c).det ≠ 0 := by
  obtain ⟨b, hb⟩ := Q484.Local.select_independent_columns A A.rank rfl
  let c := b ∘ Fin.castLE h
  have hc : LinearIndependent K (A.col ∘ c) :=
    hb.comp (Fin.castLE h) (by intro i j hij; exact Fin.ext (congrArg Fin.val hij))
  let M := A.submatrix id c
  have hi : LinearIndependent K M.col := hc
  have hr : M.transpose.rank = min (Fintype.card R) rankΓ := by
    rw [Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols,
      finrank_span_eq_card hi, Fintype.card_fin]
  obtain ⟨r, hirow⟩ := Q484.Local.select_independent_columns M.transpose _ hr
  refine ⟨c, r, hc, ?_⟩
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.linearIndependent_row_iff_isUnit.mp
  exact hirow

end Q484.Rank
