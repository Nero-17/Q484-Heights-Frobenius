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
  let u := InnerProductSpace.gramSchmidt ℝ v
  have hd (i : Fin (n+1)) : v i - u i ∈ span ℝ (Set.image v (Set.Iio i)) := by
    rw [← InnerProductSpace.span_gramSchmidt_Iio ℝ v i]
    have hh := InnerProductSpace.gramSchmidt_def'' ℝ v i
    conv_lhs => rw [hh]
    unfold u
    rw [add_sub_cancel_left]
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
  let p := (LinearMap.ker Φ.toLinearMap).subtype
  have hpre (i : Fin n) : ∃ d ∈ span ℝ (Set.image w (Set.Iio i)), p d = v i.castSucc - u i.castSucc := by
    change v i.castSucc - u i.castSucc ∈ Submodule.map p (span ℝ (Set.image w (Set.Iio i)))
    rw [Submodule.map_span]
    refine Submodule.span_mono ?_ (hd i.castSucc)
    rintro _ ⟨j, hj, rfl⟩
    have hji : j.val < i.val := hj
    let k : Fin n := ⟨j.val, lt_trans hji i.isLt⟩
    have he : k.castSucc = j := Fin.ext rfl
    exact ⟨w k, ⟨k, hji, rfl⟩, (initialBasis k).symm.trans (congrArg v he)⟩
  choose d hm he using hpre
  let t := fun i => w i - d i
  have ht (i : Fin n) : u i.castSucc = (t i : E) := by
    change u i.castSucc = p (w i - d i)
    rw [map_sub, he, initialBasis]
    change _ = (w i : E) - ((w i : E) - _)
    abel
  refine ⟨u, t, InnerProductSpace.gramSchmidt_pairwise_orthogonal ℝ v, hd, ?_, ?_, ht⟩
  · intro i j hij
    change ⟪(t i : E), (t j : E)⟫ = 0
    rw [← ht, ← ht]
    exact InnerProductSpace.gramSchmidt_orthogonal ℝ v (fun h => hij (Fin.castSucc_injective _ h))
  · intro i
    unfold t
    rw [sub_sub_cancel]
    exact hm i

end Q484.OneEquation
