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
  have tri : ∀ {F : Type _} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      {m : ℕ} (f : Fin m → F) (i : Fin m),
      f i - gramSchmidt ℝ f i ∈ span ℝ (f '' Set.Iio i) := by
    intro F _ _ m f i
    rw [← span_gramSchmidt_Iio ℝ f i]
    have h := gramSchmidt_def'' ℝ f i
    rw [show f i - gramSchmidt ℝ f i = _ from congrArg (fun x => x - gramSchmidt ℝ f i) h]
    rw [add_sub_cancel_left]
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
  refine ⟨gramSchmidt ℝ v, gramSchmidt ℝ w, gramSchmidt_pairwise_orthogonal ℝ v,
    tri v, gramSchmidt_pairwise_orthogonal ℝ w, tri w, ?_⟩
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have e1 := gramSchmidt_def'' ℝ v i.castSucc
    have e2 := congrArg (LinearMap.ker Φ.toLinearMap).subtype (gramSchmidt_def'' ℝ w i)
    simp only [map_add, map_sum, map_smul, Submodule.subtype_apply] at e2
    rw [initialBasis] at e1
    have hsum : (∑ j ∈ Finset.Iio i.castSucc,
        (⟪gramSchmidt ℝ v j, (w i : E)⟫ / ‖gramSchmidt ℝ v j‖ ^ 2) • gramSchmidt ℝ v j) =
        ∑ j ∈ Finset.Iio i,
        (⟪gramSchmidt ℝ w j, w i⟫ / ‖gramSchmidt ℝ w j‖ ^ 2) • ((LinearMap.ker Φ.toLinearMap).subtype (gramSchmidt ℝ w j)) := by
      symm
      apply Finset.sum_bij (fun (j : Fin n) _ => j.castSucc)
      · intro j hj
        have h := Finset.mem_Iio.mp hj
        exact Finset.mem_Iio.mpr (show j.castSucc < i.castSucc from h)
      · intro a _ b _ h
        have he := congrArg (fun x : Fin (n+1) => x.val) h
        exact Fin.ext he
      · intro j hj
        have h := Finset.mem_Iio.mp hj
        exact ⟨⟨j.val, Nat.lt_trans (show j.val < i.val from h) i.isLt⟩, Finset.mem_Iio.mpr (by change j.val < i.val; exact h), rfl⟩
      · intro j hj
        rw [ih j (Finset.mem_Iio.mp hj)]
        rfl
    simp only [Submodule.subtype_apply] at hsum
    have eq := (congrArg (fun z => gramSchmidt ℝ v i.castSucc + z) hsum).symm.trans (e1.symm.trans e2)
    exact add_right_cancel eq
end Q484.OneEquation
