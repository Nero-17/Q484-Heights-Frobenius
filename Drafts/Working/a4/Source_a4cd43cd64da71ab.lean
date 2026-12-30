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
  refine ⟨gramSchmidt ℝ v, gramSchmidt ℝ w, gramSchmidt_pairwise_orthogonal ℝ v, ?_,
    gramSchmidt_pairwise_orthogonal ℝ w, ?_, ?_⟩
  · intro i
    rw [← span_gramSchmidt_Iio ℝ v i, gramSchmidt_def'' ℝ v i, add_sub_cancel_left]
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (subset_span
      (Set.mem_image_of_mem _ (Finset.mem_Iio.mp hj : j < i)))
  · intro i
    rw [← span_gramSchmidt_Iio ℝ w i, gramSchmidt_def'' ℝ w i, add_sub_cancel_left]
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (subset_span
      (Set.mem_image_of_mem _ (Finset.mem_Iio.mp hj : j < i)))
  · intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have h1 := gramSchmidt_def'' ℝ v i.castSucc
      have h2 := congrArg (LinearMap.ker Φ.toLinearMap).subtype (gramSchmidt_def'' ℝ w i)
      rw [map_add, map_sum] at h2
      rw [initialBasis] at h1
      have he := h1.symm.trans h2
      refine add_right_cancel (he.trans ?_)
      apply congrArg (fun x : E => (LinearMap.ker Φ.toLinearMap).subtype (gramSchmidt ℝ w i) + x)
      refine Finset.sum_bij (fun j _ => j.castSucc) ?_ ?_ ?_ ?_
      · intro j hj
        simpa using hj
      · intro j _ k _ h
        exact Fin.castSucc_injective _ h
      · intro j hj
        have hj' : j.val < i.val := Finset.mem_Iio.mp hj
        let k : Fin n := ⟨j.val, lt_trans hj' i.isLt⟩
        have hk : k < i := hj'
        exact ⟨k, Finset.mem_Iio.mpr hk, Fin.ext rfl⟩
      · intro j hj
        rw [ih j (Finset.mem_Iio.mp hj), map_smul]
        rfl
end Q484.OneEquation
