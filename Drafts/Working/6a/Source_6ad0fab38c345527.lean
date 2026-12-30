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

  let u := gramSchmidt ℝ v
  let f := (LinearMap.ker Φ.toLinearMap).subtype
  have hu (i : Fin (n+1)) : v i - u i ∈ span ℝ (v '' Set.Iio i) := by
    rw [← span_gramSchmidt_Iio ℝ v i]
    unfold u
    rw [gramSchmidt_def'' ℝ v i]
    rw [add_sub_cancel_left]
    apply Submodule.sum_mem
    intro j hj
    exact smul_mem _ _ (subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
  have hmap (i : Fin n) : (span ℝ (w '' Set.Iio i)).map f = span ℝ (v '' Set.Iio i.castSucc) := by
    rw [map_span, Set.image_image]
    congr 1
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hj, initialBasis j⟩
    · rintro ⟨j, hj, rfl⟩
      change j < i.castSucc at hj
      let k : Fin n := ⟨j.val, lt_trans (show j.val < i.val from hj) i.isLt⟩
      have he : k.castSucc = j := Fin.ext rfl
      exact ⟨k, show k < i from hj, (initialBasis k).symm.trans (congrArg v he)⟩
  have hmem (i : Fin n) : u i.castSucc ∈ LinearMap.ker Φ.toLinearMap := by
    have h := hu i.castSucc
    rw [← hmap] at h
    obtain ⟨y, _, hy⟩ := h
    rw [initialBasis] at hy
    have hsub : (w i : E) - u i.castSucc ∈ LinearMap.ker Φ.toLinearMap := hy ▸ (show f y ∈ LinearMap.ker Φ.toLinearMap from y.property)
    simpa using (LinearMap.ker Φ.toLinearMap).sub_mem (w i).property hsub
  let t : Fin n → LinearMap.ker Φ.toLinearMap := fun i => ⟨u i.castSucc, hmem i⟩
  refine ⟨u, t, gramSchmidt_pairwise_orthogonal ℝ v, hu, ?_, ?_, fun _ => rfl⟩
  · intro i j hij
    exact gramSchmidt_orthogonal ℝ v (show i.castSucc ≠ j.castSucc from fun h => hij (Fin.ext (congrArg (fun a : Fin (n+1) => a.val) h)))
  · intro i
    have h := hu i.castSucc
    rw [← hmap, initialBasis] at h
    obtain ⟨y, hy, he⟩ := h
    have eq : y = w i - t i := Subtype.ext he
    exact eq ▸ hy
end Q484.OneEquation
