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
  refine ⟨gramSchmidt ℝ v, gramSchmidt ℝ w, gramSchmidt_pairwise_orthogonal ℝ v,
    ?_, gramSchmidt_pairwise_orthogonal ℝ w, ?_, ?_⟩
  · intro i
    rw [← span_gramSchmidt_Iio ℝ v i]
    have h := gramSchmidt_def'' ℝ v i
    rw [add_comm, ← sub_eq_iff_eq_add] at h
    rw [h]
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
  · intro i
    rw [← span_gramSchmidt_Iio ℝ w i]
    have h := gramSchmidt_def'' ℝ w i
    rw [add_comm, ← sub_eq_iff_eq_add] at h
    rw [h]
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have eqv := gramSchmidt_def'' ℝ v i.castSucc
    have eqw := congrArg (LinearMap.ker Φ.toLinearMap).subtype (gramSchmidt_def'' ℝ w i)
    rw [map_add, map_sum] at eqw
    have sums : (∑ j ∈ Finset.Iio i.castSucc,
        (⟪gramSchmidt ℝ v j, v i.castSucc⟫ / (‖gramSchmidt ℝ v j‖ : ℝ)^2) • gramSchmidt ℝ v j) =
        ∑ j ∈ Finset.Iio i, (LinearMap.ker Φ.toLinearMap).subtype
          ((⟪gramSchmidt ℝ w j, w i⟫ / (‖gramSchmidt ℝ w j‖ : ℝ)^2) • gramSchmidt ℝ w j) := by
      symm
      apply Finset.sum_bij (fun j _ => j.castSucc)
      · intro j hj
        simpa using hj
      · intro a _ b _ h
        exact Fin.ext (congrArg Fin.val h)
      · intro j hj
        have hj' : j.val < i.val := Finset.mem_Iio.mp hj
        let k : Fin n := ⟨j.val, lt_trans hj' i.isLt⟩
        exact ⟨k, Finset.mem_Iio.mpr (show k < i from hj'), rfl⟩
      · intro j hj
        rw [ih j (Finset.mem_Iio.mp hj), initialBasis, map_smul]
        rfl
    rw [sums, initialBasis] at eqv
    exact add_right_cancel (eqv.symm.trans eqw)
end Q484.OneEquation
