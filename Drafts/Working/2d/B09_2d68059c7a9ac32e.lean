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
  let u := gramSchmidt ℝ v
  have hu (i : Fin (n+1)) : v i - u i ∈ span ℝ (v  '' Set.Iio i) := by
    rw [← span_gramSchmidt_Iio]
    dsimp [u]
    rw [gramSchmidt_def ℝ v i, sub_sub_cancel]
    apply Submodule.sum_mem
    intro j hj
    exact (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (Submodule.subset_span (s := gramSchmidt ℝ v '' Set.Iio i) ⟨j, Finset.mem_Iio.mp hj, rfl⟩)))
      ((ℝ ∙ gramSchmidt ℝ v j).starProjection_apply_mem (v i))
  have aux (i : Fin n) (x : E) (hx : x ∈ span ℝ (v '' Set.Iio i.castSucc)) :
      ∃ y ∈ span ℝ (w '' Set.Iio i), (y : E) = x := by
    induction hx using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨j, hj, rfl⟩ := ha
      have hji : j.val < i.val := hj
      let k : Fin n := ⟨j.val, lt_trans hji i.isLt⟩
      exact ⟨w k, Submodule.subset_span ⟨k, hji, rfl⟩, (initialBasis k).symm⟩
    | zero => exact ⟨0, Submodule.zero_mem _, rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨p, hp, rfl⟩ := ha
      obtain ⟨q, hq, rfl⟩ := hb
      exact ⟨p + q, Submodule.add_mem _ hp hq, rfl⟩
    | smul a b _ hb =>
      obtain ⟨p, hp, rfl⟩ := hb
      exact ⟨a • p, Submodule.smul_mem _ a hp, rfl⟩
  choose d hd he using fun i : Fin n => aux i _ (hu i.castSucc)
  let t := fun i => w i - d i
  have ht (i : Fin n) : u i.castSucc = (t i : E) := by
    change u i.castSucc = (w i : E) - (d i : E)
    rw [he, initialBasis, sub_sub_cancel]
  refine ⟨u, t, gramSchmidt_pairwise_orthogonal ℝ v, hu, ?_, ?_, ht⟩
  · intro i j hij
    change ⟪(t i : E), (t j : E)⟫ = 0
    rw [← ht, ← ht]
    exact gramSchmidt_orthogonal ℝ v (fun h => hij (Fin.castSucc_injective _ h))
  · intro i
    simpa [t] using hd i

end Q484.OneEquation
