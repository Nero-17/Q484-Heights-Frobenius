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
    rw [← span_gramSchmidt_Iio]
    have he := gramSchmidt_def'' ℝ v i
    change v i = u i + _ at he
    rw [sub_eq_iff_eq_add'.mpr he]
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
  let φ := (LinearMap.ker Φ.toLinearMap).subtype
  have hsub (i : Fin n) : v '' Set.Iio i.castSucc ⊆ φ '' (w '' Set.Iio i) := by
    rintro _ ⟨j,hj,rfl⟩
    have hj' : j.val < i.val := hj
    let k : Fin n := ⟨j.val, hj'.trans i.isLt⟩
    have he : k.castSucc = j := Fin.ext rfl
    exact ⟨w k, ⟨k, show k < i from hj',rfl⟩, by rw [← he, initialBasis]; rfl⟩
  have hex (i : Fin n) : ∃ z ∈ span ℝ (w '' Set.Iio i), φ z = v i.castSucc - u i.castSucc := by
    change v i.castSucc - u i.castSucc ∈ (span ℝ (w '' Set.Iio i)).map φ
    rw [map_span]
    exact span_mono (hsub i) (hd _)
  choose z hz he using hex
  let t := fun i => w i - z i
  have ht (i : Fin n) : u i.castSucc = (t i : E) := by
    change u i.castSucc = φ (w i - z i)
    rw [map_sub, he, initialBasis]
    change u i.castSucc = (w i : E) - ((w i : E) - u i.castSucc)
    abel
  refine ⟨u,t,gramSchmidt_pairwise_orthogonal ℝ v,hd,?_,?_,ht⟩
  · intro i j hij
    change ⟪(t i : E),(t j : E)⟫ = 0
    rw [← ht, ← ht]
    exact gramSchmidt_orthogonal ℝ v (fun h => hij (Fin.ext (congrArg (fun a : Fin (n+1) => a.val) h)))
  · intro i
    simpa [t] using hz i
end Q484.OneEquation
