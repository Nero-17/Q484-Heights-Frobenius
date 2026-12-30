import Q484.HeightGrid.MarkConstant
import Q484.Mixed.SeriesProduct

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Mixed MvPolynomial
open scoped Classical
noncomputable section

theorem n17UniformPositionDen {I J F A : Type} [Field F] [NumberField F] [Nonempty (MarkParam I J)]
    (s : Finset A) (n : A → ℕ) (T : ∀ a, Fin (n a) → Type)
    (P : ∀ a i, MarkSeries I J F (T a i)) :
    ∃ U : A → Type, ∃ W : ∀ a, MarkSeries I J F (U a),
      (∀ a c, (W a).layer c =
        seriesProduct Finset.univ (fun i => (P a i).layer c)) ∧
      (∀ c h, (MarkSeries.sum s W).layer c h =
        ∑ a ∈ s, seriesProduct Finset.univ (fun i => (P a i).layer c) h) ∧
      ∀ (c : I → F) (base N factor A₁ D J₁ : ℕ) (d p : ∀ a, Fin (n a) → ℕ),
        (∀ a ∈ s, ∀ i, (P a i).layerIntegral c base N factor A₁ (d a i) (p a i)) →
        (∀ a ∈ s, ∑ i, d a i ≤ D) → (∀ a ∈ s, ∑ i, p a i ≤ J₁) →
        (MarkSeries.sum s W).layerIntegral c base N factor A₁ D J₁ ∧
        clearsGrid (jetDenominator base N factor A₁ D J₁)
          (jetCut ((MarkSeries.sum s W).layer c) A₁) := by
  classical
  have build (a : A) (S : Finset (Fin (n a))) :
      ∃ U : Type, ∃ W : MarkSeries I J F U,
        (∀ c, W.layer c = seriesProduct S (fun i => (P a i).layer c)) ∧
        ∀ (c : I → F) (base N factor cut : ℕ) (d p : Fin (n a) → ℕ),
          (∀ i, (P a i).layerIntegral c base N factor cut (d i) (p i)) →
          W.layerIntegral c base N factor cut (∑ i ∈ S, d i) (∑ i ∈ S, p i) := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨Unit, MarkSeries.constant 1, ?_, ?_⟩
      · intro c
        funext h
        rw [MarkSeries.constant_layer, seriesProduct_empty, map_one]
      · intro c base N factor cut d p _
        exact MarkSeries.constant_integral c 1 (u := 0) (v := 0)
          (Nat.zero_le _) (Nat.zero_le _) ⟨1, by simp⟩
    | @insert i S hi ih =>
      obtain ⟨U, W, hW, hI⟩ := ih
      refine ⟨_, (P a i).multiply W, ?_, ?_⟩
      · intro c
        rw [MarkSeries.multiply_layer, hW c, seriesProduct_insert S _ hi]
      · intro c base N factor cut d p hp
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        exact MarkSeries.layerIntegral.multiply (hp i) (hI c base N factor cut d p hp)
  choose U W both using fun a => build a Finset.univ
  refine ⟨U, W, fun a => (both a).1, ?_, ?_⟩
  · intro c h
    rw [MarkSeries.sum_layer]
    exact Finset.sum_congr rfl fun a _ => congrFun ((both a).1 c) h
  intro c base N factor A₁ D J₁ d p hp hd hj
  have hw : (MarkSeries.sum s W).layerIntegral c base N factor A₁ D J₁ := by
    refine MarkSeries.layerIntegral.sum s W ?_
    intro a ha h hh b hb
    obtain ⟨l,k,u,v,hl,hs,hk,hu,hv,hc⟩ :=
      (both a).2 c base N factor A₁ (d a) (p a) (hp a ha) h hh b hb
    have hd' := hd a ha
    have hj' := hj a ha
    exact ⟨l,k,u,v,hl,hs,by omega,by omega,by omega,hc⟩
  exact ⟨hw, hw.toIntegral.clear⟩

end
end Q484.HeightGrid
