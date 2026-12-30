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
  have hd (i : Fin (n+1)) : v i - u i ∈ span ℝ (v '' Set.Iio i) := by
    have he := gramSchmidt_def'' ℝ v i
    rw [← span_gramSchmidt_Iio ℝ v i]
    change v i - gramSchmidt ℝ v i ∈ _
    rw [he, add_sub_cancel_left]
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
  let j := (LinearMap.ker Φ.toLinearMap).subtype
  have hmap (i : Fin n) : (span ℝ (w '' Set.Iio i)).map j =
      span ℝ (v '' Set.Iio i.castSucc) := by
    rw [Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hk, initialBasis k⟩
    · rintro ⟨k, hk, rfl⟩
      have hkn : k.val < n := lt_trans (show k.val < i.val from hk) i.isLt
      let l : Fin n := ⟨k.val, hkn⟩
      exact ⟨w l, ⟨l, show l.val < i.val from hk, rfl⟩, (initialBasis l).symm⟩
  have hm (i : Fin n) := hd i.castSucc
  have hs (i : Fin n) : ∃ z ∈ span ℝ (w '' Set.Iio i), j z = v i.castSucc - u i.castSucc := by
    have h := hm i
    rw [← hmap i] at h
    exact h
  choose z hz he using hs
  let t := fun i => w i - z i
  have ht (i : Fin n) : u i.castSucc = (t i : E) := by
    change u i.castSucc = j (w i - z i)
    rw [map_sub, he i, initialBasis i]
    change _ = (w i : E) - ((w i : E) - _)
    abel
  refine ⟨u, t, gramSchmidt_pairwise_orthogonal ℝ v, hd, ?_, ?_, ht⟩
  · intro a b hab
    change ⟪(t a : E), (t b : E)⟫ = 0
    rw [← ht, ← ht]
    exact gramSchmidt_orthogonal ℝ v (fun h => hab (Fin.castSucc_injective _ h))
  · intro i
    simpa [t] using hz i

end Q484.OneEquation
