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
  have hu : ∀ i, v i - u i ∈ span ℝ (v '' Set.Iio i) := by
    intro i
    rw [← span_gramSchmidt_Iio ℝ v i]
    have he := gramSchmidt_def'' ℝ v i
    unfold u
    rw [sub_eq_iff_eq_add.mpr (he.trans (add_comm _ _))]
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
  let S := LinearMap.ker Φ.toLinearMap
  have him (i : Fin n) : v '' Set.Iio i.castSucc =
      S.subtype '' (w '' Set.Iio i) := by
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hji : j.val < i.val := hj
      let k : Fin n := ⟨j.val, hji.trans i.isLt⟩
      exact ⟨w k, ⟨k, hji, rfl⟩, (initialBasis k).symm⟩
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨j.castSucc, show j.val < i.val from hj, initialBasis j⟩
  have hex (i : Fin n) : ∃ y ∈ span ℝ (w '' Set.Iio i),
      (y : E) = v i.castSucc - u i.castSucc := by
    have h := hu i.castSucc
    rw [him, ← Submodule.map_span] at h
    exact h
  choose y hy he using hex
  let t := fun i => w i - y i
  have ht (i : Fin n) : u i.castSucc = (t i : E) := by
    change _ = (w i : E) - (y i : E)
    rw [he, initialBasis, sub_sub_cancel]
  refine ⟨u, t, gramSchmidt_pairwise_orthogonal ℝ v, hu, ?_, ?_, ht⟩
  · intro i j hij
    change ⟪(t i : E), (t j : E)⟫ = 0
    rw [← ht, ← ht]
    exact gramSchmidt_orthogonal ℝ v (fun h => hij (Fin.ext (congrArg (fun a : Fin (n+1) => a.val) h)))
  · intro i
    dsimp [t]
    rw [sub_sub_cancel]
    exact hy i

end Q484.OneEquation
