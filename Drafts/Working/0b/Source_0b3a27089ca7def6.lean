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

  refine ⟨gramSchmidt ℝ v, gramSchmidt ℝ w, gramSchmidt_pairwise_orthogonal ℝ v,
    ?_, gramSchmidt_pairwise_orthogonal ℝ w, ?_, ?_⟩
  · intro i
    rw [gramSchmidt_def ℝ v i, sub_sub_cancel, ← span_gramSchmidt_Iio ℝ v i]
    simp_rw [starProjection_singleton]
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
      (subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
  · intro i
    rw [gramSchmidt_def ℝ w i, sub_sub_cancel, ← span_gramSchmidt_Iio ℝ w i]
    simp_rw [starProjection_singleton]
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
      (subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
  · intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rw [gramSchmidt_def ℝ v i.castSucc, gramSchmidt_def ℝ w i, initialBasis]
      simp_rw [starProjection_singleton]
      rw [Submodule.coe_sub, Submodule.coe_sum]
      apply congrArg (fun z : E => (w i : E) - z)
      symm
      refine Finset.sum_bij (fun j _ => j.castSucc) ?_ ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_Iio.mpr (Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_Iio.mp hj))
      · intro j _ k _ he
        have hv := congrArg (fun x : Fin (n+1) => x.val) he
        exact Fin.ext hv
      · intro j hj
        have hji : j < i.castSucc := Finset.mem_Iio.mp hj
        change j.val < i.val at hji
        refine ⟨⟨j.val, hji.trans i.isLt⟩, Finset.mem_Iio.mpr ?_, ?_⟩
        · exact hji
        · exact Fin.ext rfl
      · intro j hj
        rw [ih j (Finset.mem_Iio.mp hj)]
        rfl

end Q484.OneEquation
