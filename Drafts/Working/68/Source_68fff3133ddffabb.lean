import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

namespace Q484.OneEquation
open Module Submodule InnerProductSpace
open scoped RealInnerProductSpace

theorem bench15_B09 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Φ : E →L[ℝ] ℝ) {n : ℕ}
    (v : Fin (n+1) → E) (w : Fin n → LinearMap.ker Φ.toLinearMap)
    (_hv : LinearIndependent ℝ v) (_hw : LinearIndependent ℝ w)
    (initialBasis : ∀ i : Fin n, v i.castSucc = (w i : E)) :
    ∃ (u : Fin (n+1) → E) (t : Fin n → LinearMap.ker Φ.toLinearMap),
      (Pairwise fun i j => ⟪u i,u j⟫ = 0) ∧
      (∀ i, v i - u i ∈ span ℝ (v '' Set.Iio i)) ∧
      (Pairwise fun i j => ⟪t i,t j⟫ = 0) ∧
      (∀ i, w i - t i ∈ span ℝ (w '' Set.Iio i)) ∧
      ∀ i : Fin n, u i.castSucc = (t i : E) := by
  classical
  let t := gramSchmidt ℝ w
  let a : Fin n → E := fun i => t i
  let u : Fin (n+1) → E := Fin.snoc a (gramSchmidt ℝ v (Fin.last n))
  have hui (i : Fin n) : u i.castSucc = (t i : E) := by simp [u, a]
  have hul : u (Fin.last n) = gramSchmidt ℝ v (Fin.last n) := by simp [u]
  have ht (i : Fin n) : w i - t i ∈ span ℝ (w '' Set.Iio i) := by
    rw [← span_gramSchmidt_Iio ℝ w i]
    have he := gramSchmidt_def'' ℝ w i
    rw [show w i - t i = _ from sub_eq_iff_eq_add'.mpr he]
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
  have hor (i : Fin n) : ⟪u (Fin.last n), u i.castSucc⟫ = 0 := by
    rw [hul, hui]
    have hm : t i ∈ span ℝ (w '' Set.Iic i) := gramSchmidt_mem_span ℝ w le_rfl
    generalize t i = z at hm ⊢
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, _, rfl⟩ := hx
      rw [← initialBasis]
      exact gramSchmidt_inv_triangular ℝ v (Fin.castSucc_lt_last j)
    | zero => simp
    | add x y _ _ hx hy => simp [inner_add_right, hx, hy]
    | smul c x _ hx => simp [inner_smul_right, hx]
  refine ⟨u, t, ?_, ?_, gramSchmidt_pairwise_orthogonal ℝ w, ht, hui⟩
  · intro i j hij
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => exact (hij rfl).elim
      | cast j => exact hor j
    | cast i =>
      cases j using Fin.lastCases with
      | last => rw [real_inner_comm]; exact hor i
      | cast j =>
        rw [hui, hui]
        exact gramSchmidt_orthogonal ℝ w (show i ≠ j from fun h => hij (congrArg Fin.castSucc h))
  · intro i
    cases i using Fin.lastCases with
    | last =>
      rw [hul, ← span_gramSchmidt_Iio ℝ v (Fin.last n)]
      have he := gramSchmidt_def'' ℝ v (Fin.last n)
      rw [show v (Fin.last n) - gramSchmidt ℝ v (Fin.last n) = _ from sub_eq_iff_eq_add'.mpr he]
      exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
    | cast i =>
      rw [initialBasis, hui]
      have hm := ht i
      let f := (LinearMap.ker Φ.toLinearMap).subtype
      have hmap : f (w i - t i) ∈ (span ℝ (w '' Set.Iio i)).map f := ⟨_, hm, rfl⟩
      rw [map_span] at hmap
      refine span_mono ?_ hmap
      rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨j.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hj, initialBasis j⟩
end Q484.OneEquation
