import Mathlib

namespace Q484.Height.GeoN30
variable {L : Type} [Field L]

theorem swapDiagonal (J : Matrix (Fin 2) (Fin 2) L) (a b : L) (hne : a ≠ b)
    (swap : J * Matrix.diagonal ![a,b] = Matrix.diagonal ![b,a] * J) :
    J 0 0 = 0 ∧ J 1 1 = 0 := by
  have h₀ := congrArg (fun M : Matrix (Fin 2) (Fin 2) L => M 0 0) swap
  have h₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) L => M 1 1) swap
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply] at h₀ h₁
  constructor
  · by_contra h
    exact hne (mul_left_cancel₀ h (h₀.trans (mul_comm _ _)))
  · by_contra h
    exact hne.symm (mul_left_cancel₀ h (h₁.trans (mul_comm _ _)))

theorem swapEntries (k : Type) [Field k] [Algebra k L]
    (J : Matrix (Fin 2) (Fin 2) L) (a b : L) (hne : a ≠ b)
    (swap : J * Matrix.diagonal ![a,b] = Matrix.diagonal ![b,a] * J)
    (q : k) (hq : q ≠ 0) (prod : J 0 1 * J 1 0 = algebraMap k L q) :
    J 1 0 = algebraMap k L q / J 0 1 ∧
    ∀ (X Y : Fin 2 → k) (i j : Fin 2),
      (Matrix.diagonal (fun r => algebraMap k L (X r)) +
        Matrix.diagonal (fun r => algebraMap k L (Y r)) * J) i j ∈
        IntermediateField.adjoin k {J 0 1} := by
  obtain ⟨h₀,h₁⟩ := swapDiagonal J a b hne swap
  have hn := left_ne_zero_of_mul (prod.trans_ne ((map_ne_zero (algebraMap k L)).mpr hq))
  have he : J 1 0 = algebraMap k L q / J 0 1 :=
    (eq_div_iff hn).mpr ((mul_comm _ _).trans prod)
  refine ⟨he, ?_⟩
  let F := IntermediateField.adjoin k {J 0 1}
  have hu : J 0 1 ∈ F := IntermediateField.subset_adjoin k _ (by simp)
  have hJ : ∀ i j, J i j ∈ F := by
    intro i j
    fin_cases i <;> fin_cases j
    · change J 0 0 ∈ F
      rw [h₀]
      exact F.zero_mem
    · exact hu
    · change J 1 0 ∈ F
      rw [he]
      exact IntermediateField.div_mem F (F.algebraMap_mem q) hu
    · change J 1 1 ∈ F
      rw [h₁]
      exact F.zero_mem
  intro X Y i j
  rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.diagonal_apply]
  apply F.add_mem
  · split
    · exact F.algebraMap_mem _
    · exact F.zero_mem
  · exact F.mul_mem (F.algebraMap_mem _) (hJ i j)

end Q484.Height.GeoN30
