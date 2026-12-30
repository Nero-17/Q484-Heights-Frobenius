import Mathlib
open CategoryTheory AlgebraicGeometry Function.locallyFinsuppWithin
open scoped Classical
set_option maxHeartbeats 1600000 in
theorem Q484.Local.n9ClosedImmersionCyclePushforward :
open CategoryTheory AlgebraicGeometry in
open scoped Classical in
∀ {R B : Scheme.{0}} (j : R ⟶ B) [IsClosedImmersion j],
    let wx := fun x : R => topologicalKrullDim ↥(closure ({x} : Set R))
    let wy := fun y : B => topologicalKrullDim ↥(closure ({y} : Set B))
    (∀ x : R, j.residueDegree x = 1 ∧ wx x = wy (j x) ∧
      AlgebraicCycle.mapCoeff j wx wy x = 1) ∧
    ∀ (C : Finset B) (x : ↥C → R) (w : ↥C → ℕ),
      AlgebraicCycle.map j wx wy
        (∑ q : ↥C, Function.locallyFinsuppWithin.single (x q) (w q) : AlgebraicCycle R ℕ) =
        (∑ q : ↥C, Function.locallyFinsuppWithin.single (j (x q)) (w q) : AlgebraicCycle B ℕ) := by
  intro R B j hj wx wy
  have emb : Topology.IsClosedEmbedding (fun x : R => j x) := j.isClosedEmbedding
  have coeff : ∀ x : R, j.residueDegree x = 1 ∧ wx x = wy (j x) ∧
      AlgebraicCycle.mapCoeff j wx wy x = 1 := by
    intro x
    have hd : j.residueDegree x = 1 := by
      letI := (j.residueFieldMap x).hom.toAlgebra
      apply Module.finrank_of_bijective_algebraMap
      refine ⟨(j.residueFieldMap x).hom.injective, ?_⟩
      intro z
      obtain ⟨a, ha⟩ := R.residue_surjective x z
      obtain ⟨b, hb⟩ := j.stalkMap_surjective x a
      refine ⟨B.residue (j x) b, ?_⟩
      change j.residueFieldMap x (B.residue (j x) b) = z
      have h := ConcreteCategory.congr_hom (Scheme.residue_residueFieldMap j x) b
      change j.residueFieldMap x (B.residue (j x) b) = R.residue x (j.stalkMap x b) at h
      exact h.trans ((congrArg (fun a => R.residue x a) hb).trans ha)
    have he : (fun z : R => j z) '' closure ({x} : Set R) = closure ({j x} : Set B) := by
      apply Set.Subset.antisymm
      · exact Set.image_subset_iff.mpr (closure_minimal
          (Set.singleton_subset_iff.mpr (subset_closure (Set.mem_singleton (j x))))
          (isClosed_closure.preimage emb.continuous))
      · apply closure_minimal _ (emb.isClosedMap _ isClosed_closure)
        exact Set.singleton_subset_iff.mpr ⟨x, subset_closure (Set.mem_singleton x), rfl⟩
    have hw : wx x = wy (j x) := by
      change topologicalKrullDim ↥(closure ({x} : Set R)) =
        topologicalKrullDim ↥(closure ({j x} : Set B))
      rw [← he]
      exact IsHomeomorph.topologicalKrullDim_eq _
        (emb.isEmbedding.homeomorphImage (closure ({x} : Set R))).isHomeomorph
    refine ⟨hd, hw, ?_⟩
    unfold AlgebraicCycle.mapCoeff
    exact (if_pos hw).trans hd
  refine ⟨coeff, ?_⟩
  intro C x w
  apply Function.locallyFinsuppWithin.ext
  intro y
  rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply]
  by_cases hy : y ∈ Set.range (fun a : R => j a)
  · obtain ⟨a, rfl⟩ := hy
    have hf : (fun z : R => j z) ⁻¹' ({j a} : Set B) = {a} := by
      ext z
      exact emb.injective.eq_iff
    rw [hf]
    simp only [finsum_mem_singleton, (coeff a).2.2, Nat.cast_one, mul_one,
      coe_sum, Finset.sum_apply, single_apply, emb.injective.eq_iff]
  · have hf : (fun z : R => j z) ⁻¹' ({y} : Set B) = ∅ := by
      exact Set.eq_empty_of_forall_notMem (fun z hz => hy ⟨z, hz⟩)
    rw [hf]
    have hn : ∀ q : ↥C, y ≠ j (x q) := fun q h => hy ⟨x q, h.symm⟩
    simp [coe_sum, Finset.sum_apply, single_apply, hn]
