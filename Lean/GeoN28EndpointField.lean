import Mathlib

namespace Q484.Katz

theorem geoN28EndpointField {k K : Type} [Field k] [Field K] [Algebra k K]
    (U B R₀ R₁ : Matrix (Fin 2) (Fin 2) K) (e : K)
    (hB : IsUnit B.det)
    (h₀ : ∀ i j, R₀ i j ∈ Set.range (algebraMap k K))
    (h₁ : ∀ i j, R₁ i j ∈ Set.range (algebraMap k K))
    (he : e ∈ Set.range (algebraMap k K))
    (recover : R₁⁻¹ * U * !![1,0;-e,1] * R₀ = B⁻¹) :
    ∀ i j, B i j ∈ IntermediateField.adjoin k
      (Set.range (fun ij : Fin 2 × Fin 2 => U ij.1 ij.2)) := by
  let F := IntermediateField.adjoin k (Set.range (fun ij : Fin 2 × Fin 2 => U ij.1 ij.2))
  have base {x : K} (hx : x ∈ Set.range (algebraMap k K)) : x ∈ F := by
    obtain ⟨y, rfl⟩ := hx
    exact F.algebraMap_mem y
  have mul {X Y : Matrix (Fin 2) (Fin 2) K}
      (hx : ∀ i j, X i j ∈ F) (hy : ∀ i j, Y i j ∈ F) : ∀ i j, (X * Y) i j ∈ F := by
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact F.add_mem (F.mul_mem (hx i 0) (hy 0 j)) (F.mul_mem (hx i 1) (hy 1 j))
  have inv {X : Matrix (Fin 2) (Fin 2) K}
      (hx : ∀ i j, X i j ∈ F) : ∀ i j, X⁻¹ i j ∈ F := by
    have hd : X.det ∈ F := by
      rw [Matrix.det_fin_two]
      exact F.sub_mem (F.mul_mem (hx 0 0) (hx 1 1)) (F.mul_mem (hx 0 1) (hx 1 0))
    intro i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    apply F.mul_mem (F.inv_mem hd)
    rw [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j
    · exact hx 1 1
    · exact F.neg_mem (hx 0 1)
    · exact F.neg_mem (hx 1 0)
    · exact hx 0 0
  have hu : ∀ i j, U i j ∈ F := by
    intro i j
    exact IntermediateField.subset_adjoin k _ ⟨(i,j), rfl⟩
  have shear : ∀ i j, (!![1,0;-e,1] : Matrix (Fin 2) (Fin 2) K) i j ∈ F := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact F.one_mem
    · exact F.zero_mem
    · exact F.neg_mem (base he)
    · exact F.one_mem
  have back : ∀ i j, B⁻¹ i j ∈ F := by
    rw [← recover]
    have left : ∀ i j, R₁ i j ∈ F := fun i j => base (h₁ i j)
    exact mul (mul (mul (inv left) hu) shear) (fun i j => base (h₀ i j))
  have forward := inv back
  rw [Matrix.nonsing_inv_nonsing_inv B hB] at forward
  exact forward

end Q484.Katz
