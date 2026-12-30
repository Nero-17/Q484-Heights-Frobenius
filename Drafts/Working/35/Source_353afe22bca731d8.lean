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
    rw [← span_gramSchmidt_Iio ℝ v i, gramSchmidt_def'' ℝ v i, add_sub_cancel_left]
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
  · intro i
    rw [← span_gramSchmidt_Iio ℝ w i, gramSchmidt_def'' ℝ w i, add_sub_cancel_left]
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
  · intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hv := gramSchmidt_def'' ℝ v i.castSucc
      have hw := congrArg (LinearMap.ker Φ.toLinearMap).subtype (gramSchmidt_def'' ℝ w i)
      rw [map_add, map_sum] at hw
      rw [initialBasis] at hv
      simp only [RCLike.ofReal_real_eq_id, id_eq] at hv hw
      have he : (∑ j ∈ Finset.Iio i, (LinearMap.ker Φ.toLinearMap).subtype ((⟪gramSchmidt ℝ w j, w i⟫ / ‖gramSchmidt ℝ w j‖ ^ 2) • gramSchmidt ℝ w j)) = ∑ j ∈ Finset.Iio i.castSucc, (⟪gramSchmidt ℝ v j, (w i : E)⟫ / ‖gramSchmidt ℝ v j‖ ^ 2) • gramSchmidt ℝ v j := by
        refine Finset.sum_bij (fun j _ => j.castSucc) ?_ ?_ ?_ ?_
        · intro j hj
          have hji := Finset.mem_Iio.mp hj
          apply Finset.mem_Iio.mpr
          exact hji
        · intro a _ b _ h
          have hab := congrArg (fun z : Fin (n+1) => z.val) h
          exact Fin.ext hab
        · intro j hj
          have hji := Finset.mem_Iio.mp hj
          have hj' : j.val < i.val := hji
          refine ⟨⟨j.val, hj'.trans i.isLt⟩, ?_, Fin.ext rfl⟩
          apply Finset.mem_Iio.mpr
          exact hj'
        · intro j hj
          rw [ih j (Finset.mem_Iio.mp hj), map_smul]
          rfl
      rw [he] at hw
      exact add_right_cancel (hv.symm.trans hw)
end Q484.OneEquation
