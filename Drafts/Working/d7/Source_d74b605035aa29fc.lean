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

  refine ⟨gramSchmidt ℝ v, gramSchmidt ℝ w, gramSchmidt_pairwise_orthogonal ℝ v, ?_, gramSchmidt_pairwise_orthogonal ℝ w, ?_, ?_⟩
  · intro i
    rw [← span_gramSchmidt_Iio ℝ v i, gramSchmidt_def' ℝ v i, add_sub_cancel_left]
    exact Submodule.sum_mem _ fun j hj => (ℝ ∙ gramSchmidt ℝ v j).starProjection_apply_mem _ |>.elim (by aesop)
  · intro i
    rw [← span_gramSchmidt_Iio ℝ w i, gramSchmidt_def' ℝ w i, add_sub_cancel_left]
    apply Submodule.sum_mem
    intro j hj
    exact (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (subset_span (Set.mem_image_of_mem _ (Finset.mem_Iio.mp hj))))) ((ℝ ∙ gramSchmidt ℝ w j).starProjection_apply_mem _)
  · intro i
    induction i using WellFoundedLT.induction with
    | h i ih =>
      have hv := gramSchmidt_def'' ℝ v i.castSucc
      have hw := congrArg (LinearMap.ker Φ.toLinearMap).subtype (gramSchmidt_def'' ℝ w i)
      rw [map_add, map_sum] at hw
      rw [initialBasis] at hv
      apply add_right_cancel (b := ∑ j ∈ Finset.Iio i, (LinearMap.ker Φ.toLinearMap).subtype ((⟪gramSchmidt ℝ w j, w i⟫ / ‖gramSchmidt ℝ w j‖ ^ 2) • gramSchmidt ℝ w j))
      rw [← hw]
      refine Eq.trans ?_ hv.symm
      congr 1
      refine Finset.sum_bij (fun j _ => j.castSucc) (by simp) (by intro a _ b _ h; exact Fin.castSucc_injective _ h) ?_ ?_
      · intro j hj
        have hj' := Finset.mem_Iio.mp hj
        exact ⟨⟨j.val, by omega⟩, Finset.mem_Iio.mpr (by simp at hj' ⊢; omega), Fin.ext rfl⟩
      · intro j hj
        rw [ih j (Finset.mem_Iio.mp hj), initialBasis, map_smul]
        rfl
end Q484.OneEquation
