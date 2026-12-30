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
    unfold u
    rw [← span_gramSchmidt_Iio ℝ v i]
    have he := gramSchmidt_def'' ℝ v i
    nth_rw 1 [he]
    rw [add_sub_cancel_left]
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
  let f := (LinearMap.ker Φ.toLinearMap).subtype
  have hd : ∀ i : Fin n, ∃ z ∈ span ℝ (w '' Set.Iio i), f z = v i.castSucc - u i.castSucc := by
    intro i
    change v i.castSucc - u i.castSucc ∈ (span ℝ (w '' Set.Iio i)).map f
    rw [Submodule.map_span]
    apply span_mono _ (hu i.castSucc)
    rintro _ ⟨j, hj, rfl⟩
    change j.val < i.val at hj
    let k : Fin n := ⟨j.val, lt_trans hj i.isLt⟩
    have he : k.castSucc = j := Fin.ext rfl
    exact ⟨w k, ⟨k, hj, rfl⟩, by rw [← he, initialBasis]; rfl⟩
  choose z hz he using hd
  let t := fun i => w i - z i
  have ht : ∀ i : Fin n, u i.castSucc = (t i : E) := by
    intro i
    change u i.castSucc = f (w i - z i)
    rw [map_sub, he i, initialBasis]
    change u i.castSucc = (w i : E) - ((w i : E) - u i.castSucc)
    abel
  refine ⟨u, t, gramSchmidt_pairwise_orthogonal ℝ v, hu, ?_, ?_, ht⟩
  · intro i j hij
    change ⟪(t i : E), (t j : E)⟫ = 0
    rw [← ht, ← ht]
    exact gramSchmidt_orthogonal ℝ v (fun h => hij (Fin.ext (congrArg (fun k : Fin (n+1) => k.val) h)))
  · intro i
    simpa [t] using hz i
end Q484.OneEquation
