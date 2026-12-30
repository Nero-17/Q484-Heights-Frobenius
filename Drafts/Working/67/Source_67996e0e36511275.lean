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
    rw [← span_gramSchmidt_Iio ℝ v i]
    conv_lhs => lhs; rw [gramSchmidt_def'' ℝ v i]
    change u i + _ - u i ∈ _
    rw [add_sub_cancel_left]
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
  have hz (i : Fin n) : ∃ z ∈ span ℝ (w '' Set.Iio i), (z : E) = v i.castSucc - u i.castSucc := by
    change v i.castSucc - u i.castSucc ∈ (span ℝ (w '' Set.Iio i)).map (LinearMap.ker Φ.toLinearMap).subtype
    rw [Submodule.map_span]
    apply span_mono _ (hd i.castSucc)
    rintro _ ⟨j,hj,rfl⟩
    have hj' : j.val < i.val := hj
    let k : Fin n := ⟨j.val, hj'.trans i.isLt⟩
    exact ⟨w k, ⟨k, hj', rfl⟩, (initialBasis k).symm⟩
  choose z hs he using hz
  let t := fun i => w i - z i
  have ht (i : Fin n) : u i.castSucc = (t i : E) := by
    change u i.castSucc = (w i : E) - (z i : E)
    rw [he, initialBasis, sub_sub_cancel]
  refine ⟨u,t,gramSchmidt_pairwise_orthogonal ℝ v,hd,?_,?_,ht⟩
  · intro i j hij
    change ⟪(t i : E), (t j : E)⟫ = 0
    rw [← ht, ← ht]
    exact gramSchmidt_orthogonal ℝ v (fun h => hij (Fin.castSucc_injective _ h))
  · intro i
    simpa [t] using hs i
end Q484.OneEquation
