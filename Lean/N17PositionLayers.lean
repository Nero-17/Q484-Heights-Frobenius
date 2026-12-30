import Q484.HeightGrid.MarkConstant
import Q484.Mixed.SeriesProduct

namespace Q484.HeightGrid
open Q484.Mixed MvPolynomial
open scoped Classical
noncomputable section

theorem n17PositionLayers {I J F A : Type} [Field F] [Nonempty (MarkParam I J)]
    (s : Finset A) (n : A → ℕ) (T : ∀ a, Fin (n a) → Type)
    (P : ∀ a i, MarkSeries I J F (T a i)) :
    ∃ U : A → Type, ∃ W : ∀ a, MarkSeries I J F (U a),
      (∀ a c, (W a).layer c =
        seriesProduct Finset.univ (fun i => (P a i).layer c)) ∧
      ∀ c h, (MarkSeries.sum s W).layer c h =
        ∑ a ∈ s, seriesProduct Finset.univ (fun i => (P a i).layer c) h := by
  classical
  have build (a : A) (S : Finset (Fin (n a))) :
      ∃ U : Type, ∃ W : MarkSeries I J F U,
        ∀ c, W.layer c = seriesProduct S (fun i => (P a i).layer c) := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨Unit, MarkSeries.constant 1, ?_⟩
      intro c
      funext h
      rw [MarkSeries.constant_layer, seriesProduct_empty, map_one]
    | @insert i S hi ih =>
      obtain ⟨U, W, hW⟩ := ih
      refine ⟨_, (P a i).multiply W, ?_⟩
      intro c
      rw [MarkSeries.multiply_layer, hW c, seriesProduct_insert S _ hi]
  choose U W hW using fun a => build a Finset.univ
  refine ⟨U, W, hW, ?_⟩
  intro c h
  rw [MarkSeries.sum_layer]
  exact Finset.sum_congr rfl fun a _ => congrFun (hW a c) h

end
end Q484.HeightGrid
