import Mathlib

namespace Q484.Height.GeoN30
open Matrix IntermediateField

/-- A single normalized Hodge column and complementary vector work for the
whole Betti action. The normalization identity is the output of N30line. -/
theorem commonPeriodField {K L A : Type*} [Field K] [Field L] [Algebra K L]
    (P : Matrix (Fin 2) (Fin 2) L) (X : A → Matrix (Fin 2) (Fin 2) L)
    (betti : ∀ a i j, ∃ b : K, X a i j = algebraMap K L b)
    (line : ∃ (c : L) (u : Fin 2 → K) (v : Fin 2 → L),
      c ≠ 0 ∧ (u 0 = 1 ∨ u 1 = 1) ∧ IsUnit (c • P).det ∧
      (∀ i, (c • P) i 0 = algebraMap K L (u i)) ∧
      (∀ i, (c • P) i 1 = v i) ∧
      (∀ Y : Matrix (Fin 2) (Fin 2) L,
        (c • P)⁻¹ * Y * (c • P) = P⁻¹ * Y * P)) :
    ∃ v : Fin 2 → L, ∀ a i j,
      (P⁻¹ * X a * P) i j ∈ IntermediateField.adjoin K (Set.range v) := by
  obtain ⟨c,u,v,_,_,hd,h₀,h₁,hconj⟩ := line
  refine ⟨v, ?_⟩
  let F := IntermediateField.adjoin K (Set.range v)
  let M := c • P
  have hm : ∀ i j, M i j ∈ F := by
    intro i j
    fin_cases j
    · change (c • P) i 0 ∈ F
      rw [h₀]
      exact F.algebraMap_mem _
    · change (c • P) i 1 ∈ F
      rw [h₁]
      exact IntermediateField.subset_adjoin K _ (Set.mem_range_self i)
  have hdet : M.det ∈ F := by
    rw [Matrix.det_fin_two]
    exact F.sub_mem (F.mul_mem (hm _ _) (hm _ _)) (F.mul_mem (hm _ _) (hm _ _))
  have hinv : ∀ i j, M⁻¹ i j ∈ F := by
    intro i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    refine F.mul_mem (F.inv_mem hdet) ?_
    rw [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j
    · exact hm 1 1
    · exact F.neg_mem (hm 0 1)
    · exact F.neg_mem (hm 1 0)
    · exact hm 0 0
  intro a i j
  rw [← hconj]
  change (M⁻¹ * X a * M) i j ∈ F
  rw [Matrix.mul_apply]
  apply F.sum_mem
  intro k _
  refine F.mul_mem ?_ (hm _ _)
  rw [Matrix.mul_apply]
  apply F.sum_mem
  intro l _
  obtain ⟨b,hb⟩ := betti a l k
  rw [hb]
  exact F.mul_mem (hinv _ _) (F.algebraMap_mem _)

variable {L : Type} [Field L]
private theorem generatedBound (K : Type) [Field K] [Algebra K L]
    {I : Type} [Fintype I] (x : I → L) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range x)) ≤ Fintype.card I := by
  let E := IntermediateField.adjoin K (Set.range x)
  let y : I → E := fun i => ⟨x i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  have he : IntermediateField.adjoin K (Set.range y) = ⊤ := by
    apply IntermediateField.lift_injective E
    rw [lift_adjoin, lift_top, ← Set.range_comp]
    rfl
  have ht : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range y)) E := by
    rw [he]
    exact ⟨fun a => isAlgebraic_algebraMap (A := E) (⟨a, by simp⟩ : (⊤ : IntermediateField K E))⟩
  letI : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range y)) E :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp ht
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk K (Set.range y)).trans
    (Cardinal.mk_range_le.trans_eq (Cardinal.mk_fintype I))

theorem periodBound (K : Type) [Field K] [Algebra K L] {A : Type*}
    (M : A → Matrix (Fin 2) (Fin 2) L)
    (entries : ∃ v : Fin 2 → L, ∀ a i j, M a i j ∈
      IntermediateField.adjoin K (Set.range v)) :
    Algebra.trdeg K (IntermediateField.adjoin K
      {z : L | ∃ a i j, M a i j = z}) ≤ 2 := by
  obtain ⟨v,hv⟩ := entries
  have hle : IntermediateField.adjoin K {z : L | ∃ a i j, M a i j = z} ≤
      IntermediateField.adjoin K (Set.range v) := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨a,i,j,rfl⟩
    exact hv a i j
  exact (trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion_injective hle)).trans
      ((generatedBound K v).trans (by simp))

end Q484.Height.GeoN30
