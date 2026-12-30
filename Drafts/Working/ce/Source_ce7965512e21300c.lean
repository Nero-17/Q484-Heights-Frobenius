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

  let F := LinearMap.ker Φ.toLinearMap
  let t := gramSchmidt ℝ w
  let a : Fin n → E := fun i => (t i : E)
  let b := gramSchmidt ℝ v (Fin.last n)
  have tri {m : ℕ} (f : Fin m → F) (i : Fin m) : f i - gramSchmidt ℝ f i ∈ span ℝ (f '' Set.Iio i) := by
    rw [← span_gramSchmidt_Iio ℝ f i]
    have h := gramSchmidt_def'' ℝ f i
    rw [show f i - gramSchmidt ℝ f i = ∑ j ∈ Finset.Iio i, (⟪gramSchmidt ℝ f j, f i⟫ / (‖gramSchmidt ℝ f j‖ : ℝ)^2) • gramSchmidt ℝ f j from sub_eq_iff_eq_add'.mpr h]
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
  have push (i : Fin n) : v i.castSucc - a i ∈ span ℝ (v '' Set.Iio i.castSucc) := by
    have hle : span ℝ (w '' Set.Iio i) ≤ (span ℝ (v '' Set.Iio i.castSucc)).comap F.subtype := by
      apply span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      exact subset_span ⟨j.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hj, initialBasis j⟩
    rw [initialBasis]
    exact hle (tri w i)
  have orth (i : Fin n) : ⟪b,a i⟫ = 0 := by
    have hle : span ℝ (v '' Set.Iio i.castSucc) ≤ span ℝ (v '' Set.Iio (Fin.last n)) := span_mono (Set.image_mono (Set.Iio_subset_Iio (Fin.castSucc_lt_last i).le))
    have ha : a i ∈ span ℝ (v '' Set.Iio (Fin.last n)) := by
      have h := Submodule.sub_mem _ (subset_span (show v i.castSucc ∈ v '' Set.Iio (Fin.last n) from ⟨_,Fin.castSucc_lt_last i,rfl⟩)) (hle (push i))
      simpa using h
    rw [← span_gramSchmidt_Iio ℝ v (Fin.last n)] at ha
    revert ha
    generalize a i = z
    intro ha
    induction ha using Submodule.span_induction with
    | mem x hx => obtain ⟨j,hj,rfl⟩ := hx; exact gramSchmidt_orthogonal ℝ v (ne_of_gt hj)
    | zero => simp
    | add x y _ _ hx hy => simp [inner_add_right,hx,hy]
    | smul c x _ hx => simp [inner_smul_right,hx]
  refine ⟨Fin.snoc a b,t,?_,?_,gramSchmidt_pairwise_orthogonal ℝ w,tri w,fun i => by simp [a]⟩
  · intro i j hij
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · exact (hij rfl).elim
    · simp only [Fin.snoc_last,Fin.snoc_castSucc]
      exact orth _
    · simp only [Fin.snoc_castSucc,Fin.snoc_last]
      rw [real_inner_comm]
      exact orth _
    · simp only [Fin.snoc_castSucc]
      exact gramSchmidt_orthogonal ℝ w (fun h => hij (congrArg Fin.castSucc h))
  · intro i
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, ← span_gramSchmidt_Iio ℝ v (Fin.last n)]
      unfold b
      have h := gramSchmidt_def'' ℝ v (Fin.last n)
      rw [show v (Fin.last n) - gramSchmidt ℝ v (Fin.last n) = ∑ j ∈ Finset.Iio (Fin.last n), (⟪gramSchmidt ℝ v j, v (Fin.last n)⟫ / (‖gramSchmidt ℝ v j‖ : ℝ)^2) • gramSchmidt ℝ v j from sub_eq_iff_eq_add'.mpr h]
      exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
    | cast i => simpa using push i
end Q484.OneEquation
