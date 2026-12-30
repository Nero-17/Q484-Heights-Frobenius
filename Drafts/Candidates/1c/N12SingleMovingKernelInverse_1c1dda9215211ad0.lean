import Q484.HeightFull.Rank61SingleMatrix
open Q484.Height Q484.HeightGrid Q484.Crystal Matrix
open scoped Classical Matrix
theorem Q484.HeightGrid.singleMovingKernelInverseN12 :
∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (T W : Matrix (Col I J) (Col I J) ℂ),
    W * T = 1 →
    (∀ x : Col I J → ℂ, x ∘ selectCol = 0 → (W *ᵥ x) ∘ selectCol = 0) →
    (singleMatrix T)ᵀ * (singleMatrix W)ᵀ = 1 := by
  intro I J _ _ _ _ _ _ T W hw hkeep
  suffices h : singleMatrix W * singleMatrix T = 1 by
    rw [← Matrix.transpose_mul, h, Matrix.transpose_one]
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, singleMatrix_apply, singleMatrix_apply]
  let x : SingleCol I J → ℂ := Pi.single i 1
  let y := T *ᵥ (x ∘ collapseCol)
  have hz : ((y ∘ selectCol) ∘ collapseCol - y) ∘ selectCol = 0 := by
    funext j
    simp only [Function.comp_apply, Pi.sub_apply, collapse_select, sub_self, Pi.zero_apply]
  have h := hkeep _ hz
  rw [Matrix.mulVec_sub] at h
  have he : W *ᵥ y = x ∘ collapseCol := by
    unfold y
    rw [Matrix.mulVec_mulVec, hw, Matrix.one_mulVec]
  rw [he] at h
  funext j
  have hj := congrFun h j
  simp only [Function.comp_apply, Pi.sub_apply, collapse_select, Pi.zero_apply] at hj
  exact sub_eq_zero.mp hj
