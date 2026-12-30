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
  let S := LinearMap.ker Φ.toLinearMap
  have hu (i : Fin (n+1)) : v i - u i ∈ span ℝ (v '' Set.Iio i) := by
    rw [← span_gramSchmidt_Iio]
    have hsub : v i - u i = ∑ j ∈ Finset.Iio i, (⟪u j, v i⟫ / ‖u j‖ ^ 2) • u j := by
      apply sub_eq_iff_eq_add.mpr
      rw [add_comm]
      exact gramSchmidt_def'' ℝ v i
    rw [hsub]
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
  have hker (i : Fin n) : u i.castSucc ∈ S := by
    apply (show span ℝ (v '' Set.Iic i.castSucc) ≤ S from ?_) (gramSchmidt_mem_span ℝ v le_rfl)
    apply span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change j ≤ i.castSucc at hj
    let k : Fin n := ⟨j.val, by have := i.isLt; change j.val ≤ i.val at hj; omega⟩
    change v k.castSucc ∈ S
    rw [initialBasis]
    exact (w k).property
  let t : Fin n → S := fun i => ⟨u i.castSucc, hker i⟩
  refine ⟨u,t,gramSchmidt_pairwise_orthogonal ℝ v,hu,?_,?_,fun _ => rfl⟩
  · intro i j hij
    exact gramSchmidt_orthogonal ℝ v (fun h : i.castSucc = j.castSucc => hij (Fin.ext (congrArg (fun z : Fin (n+1) => z.val) h)))
  · intro i
    have hmem : S.subtype (w i - t i) ∈ Submodule.map S.subtype (span ℝ (w '' Set.Iio i)) := by
      rw [Submodule.map_span]
      change (w i : E) - u i.castSucc ∈ _
      rw [← initialBasis]
      refine span_mono ?_ (hu i.castSucc)
      rintro _ ⟨j,hj,rfl⟩
      change j.val < i.val at hj
      let k : Fin n := ⟨j.val, lt_trans hj i.isLt⟩
      exact ⟨w k, ⟨k,hj,rfl⟩, (initialBasis k).symm⟩
    obtain ⟨x,hx,he⟩ := hmem
    exact (S.subtype_injective he) ▸ hx

end Q484.OneEquation
