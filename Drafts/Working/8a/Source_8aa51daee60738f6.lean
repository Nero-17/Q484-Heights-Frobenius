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
  have hd (i : Fin (n+1)) : v i - u i ∈ span ℝ (v '' Set.Iio i) := by
    rw [← span_gramSchmidt_Iio ℝ v i]
    change v i - gramSchmidt ℝ v i ∈ _
    have he := gramSchmidt_def'' ℝ v i
    rw [sub_eq_iff_eq_add'.mpr he]
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
  let F := (LinearMap.ker Φ.toLinearMap).subtype
  have hm (i : Fin n) : v i.castSucc - u i.castSucc ∈ (span ℝ (w '' Set.Iio i)).map F := by
    rw [Submodule.map_span]
    refine span_mono ?_ (hd i.castSucc)
    rintro _ ⟨j, hj, rfl⟩
    change j < i.castSucc at hj
    let k : Fin n := ⟨j.val, lt_trans (show j.val < i.val from hj) i.isLt⟩
    exact ⟨w k, ⟨k, show k < i from hj, rfl⟩, (initialBasis k).symm⟩
  choose d hdmem hde using hm
  let t := fun i => w i - d i
  have ht (i : Fin n) : u i.castSucc = (t i : E) := by
    change u i.castSucc = F (w i - d i)
    rw [map_sub, hde i]
    change u i.castSucc = (w i : E) - _
    rw [← initialBasis i, sub_sub_cancel]
  refine ⟨u, t, gramSchmidt_pairwise_orthogonal ℝ v, hd, ?_, ?_, ht⟩
  · intro i j hij
    have h : ⟪u i.castSucc, u j.castSucc⟫ = 0 := gramSchmidt_orthogonal ℝ v (fun e => hij (Fin.castSucc_injective _ e))
    rw [ht, ht] at h
    exact h
  · intro i
    simpa [t] using hdmem i
end Q484.OneEquation
