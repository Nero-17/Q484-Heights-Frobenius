import Mathlib

namespace Q484.Height.GeoN29CM
open IntermediateField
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

/-- Either ordering of the two eigenspaces generates the same field.
The square and both coordinates belong to the same quaternion generator. -/
theorem eitherEntry (k : Type) [Field k] [CharZero k] [Algebra k L]
    (J : Matrix (Fin 2) (Fin 2) L) (h : J 0 0 = 0) (q : ℚ) (hq : q ≠ 0)
    (square : J * J = algebraMap k L (q : k) • (1 : Matrix (Fin 2) (Fin 2) L)) :
    J 0 1 * J 1 0 = algebraMap k L (q : k) ∧
    IntermediateField.adjoin k {J 0 1, J 1 0} = IntermediateField.adjoin k {J 0 1} ∧
    IntermediateField.adjoin k {J 0 1, J 1 0} = IntermediateField.adjoin k {J 1 0} ∧
    Algebra.trdeg k (IntermediateField.adjoin k {J 0 1, J 1 0}) ≤ 1 := by
  have prod := congrArg (fun X : Matrix (Fin 2) (Fin 2) L => X 0 0) square
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h, zero_mul, zero_add,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at prod
  have nz : algebraMap k L (q : k) ≠ 0 :=
    (map_ne_zero (algebraMap k L)).mpr (by exact_mod_cast hq)
  have left := left_ne_zero_of_mul (prod.trans_ne nz)
  have right := right_ne_zero_of_mul (prod.trans_ne nz)
  have eq₁ : IntermediateField.adjoin k {J 0 1, J 1 0} =
      IntermediateField.adjoin k {J 0 1} := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      have hm : J 0 1 ∈ IntermediateField.adjoin k {J 0 1} :=
        IntermediateField.subset_adjoin k _ (by simp)
      have hy : J 1 0 = algebraMap k L (q : k) / J 0 1 :=
        (eq_div_iff left).mpr ((mul_comm _ _).trans prod)
      rintro z (rfl | hz)
      · exact hm
      · rw [Set.mem_singleton_iff.mp hz, hy]
        exact IntermediateField.div_mem _ (IntermediateField.algebraMap_mem _ _) hm
    · apply IntermediateField.adjoin_le_iff.mpr
      intro z hz
      apply IntermediateField.subset_adjoin
      simp only [Set.mem_singleton_iff] at hz
      simp [hz]
  have eq₂ : IntermediateField.adjoin k {J 0 1, J 1 0} =
      IntermediateField.adjoin k {J 1 0} := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      have hm : J 1 0 ∈ IntermediateField.adjoin k {J 1 0} :=
        IntermediateField.subset_adjoin k _ (by simp)
      have hx : J 0 1 = algebraMap k L (q : k) / J 1 0 := (eq_div_iff right).mpr prod
      rintro z (rfl | hz)
      · rw [hx]
        exact IntermediateField.div_mem _ (IntermediateField.algebraMap_mem _ _) hm
      · rwa [Set.mem_singleton_iff.mp hz]
    · apply IntermediateField.adjoin_le_iff.mpr
      intro z hz
      apply IntermediateField.subset_adjoin
      simp only [Set.mem_singleton_iff] at hz
      simp [hz]
  refine ⟨prod, eq₁, eq₂, ?_⟩
  rw [eq₁]
  have hr : Set.range (fun _ : Unit => J 0 1) = {J 0 1} := by
    ext z
    constructor
    · rintro ⟨_,rfl⟩
      exact Set.mem_singleton _
    · intro hz
      exact ⟨(),(Set.mem_singleton_iff.mp hz).symm⟩
  have bound := generatedBound k (fun _ : Unit => J 0 1)
  rw [hr] at bound
  simpa using bound

end Q484.Height.GeoN29CM
