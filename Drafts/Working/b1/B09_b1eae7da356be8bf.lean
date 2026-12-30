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
  have aux {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m : ℕ} (a : Fin m → F) (i : Fin m) :
      a i - gramSchmidt ℝ a i ∈ span ℝ (a '' Set.Iio i) := by
    rw [← span_gramSchmidt_Iio ℝ a i]
    conv => enter [1, 1]; rw [gramSchmidt_def'' ℝ a i]
    rw [add_sub_cancel_left]
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
  refine ⟨gramSchmidt ℝ v, gramSchmidt ℝ w, gramSchmidt_pairwise_orthogonal ℝ v, aux v, gramSchmidt_pairwise_orthogonal ℝ w, aux w, ?_⟩
  intro i
  let F := (LinearMap.ker Φ.toLinearMap).subtype
  have hmap : span ℝ (v '' Set.Iio i.castSucc) = (span ℝ (w '' Set.Iio i)).map F := by
    rw [Submodule.map_span, Set.image_image]
    congr 1
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hj' : j.val < i.val := hj
      refine ⟨⟨j.val, by omega⟩, hj', ?_⟩
      exact (initialBasis ⟨j.val, by omega⟩).symm
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j.castSucc, hj, initialBasis j⟩
  have h1 := aux v i.castSucc
  have h2 : v i.castSucc - F (gramSchmidt ℝ w i) ∈ span ℝ (v '' Set.Iio i.castSucc) := by
    rw [hmap, initialBasis]
    exact ⟨_, aux w i, map_sub F _ _⟩
  have hd := Submodule.sub_mem _ h2 h1
  rw [sub_sub_sub_cancel_left] at hd
  have ho : ∀ x ∈ span ℝ (v '' Set.Iio i.castSucc), ⟪gramSchmidt ℝ v i.castSucc - F (gramSchmidt ℝ w i), x⟫ = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      have hj' : j.val < i.val := hj
      let k : Fin n := ⟨j.val, by omega⟩
      rw [inner_sub_left, gramSchmidt_inv_triangular ℝ v hj]
      have he : v j = F (w k) := initialBasis k
      rw [he]
      change 0 - ⟪gramSchmidt ℝ w i, w k⟫ = 0
      rw [gramSchmidt_inv_triangular ℝ w (show k < i from hj'), sub_zero]
    | zero => simp
    | add x y _ _ h k => rw [inner_add_right, h, k, add_zero]
    | smul a x _ h => rw [inner_smul_right, h, mul_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (ho _ hd))
end Q484.OneEquation
