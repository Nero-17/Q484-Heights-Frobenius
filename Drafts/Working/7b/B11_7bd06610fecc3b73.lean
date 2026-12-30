import Q484.Unnumbered.ProjectionBasis
import Q484.Unnumbered.ProjectionZ
import Q484.Unnumbered.FiniteBalls

namespace Q484.OneEquation
open Submodule

theorem bench15_B11 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (Φ : E →L[ℝ] ℝ) (integral : ∀ x ∈ L, ∃ n : ℤ, Φ x = (n : ℝ))
    (nonzero : ∃ x ∈ L, Φ x ≠ 0) :
    let K := L.comap ((LinearMap.ker Φ.toLinearMap).subtype.restrictScalars ℤ)
    (∀ x : LinearMap.ker Φ.toLinearMap, x ∈ K ↔ (x : E) ∈ L) ∧
    ∃ _hd : DiscreteTopology K, IsZLattice ℝ K ∧
      ∃ w : Fin (Module.finrank ℝ (LinearMap.ker Φ.toLinearMap)) →
        LinearMap.ker Φ.toLinearMap, LinearIndependent ℝ w ∧ span ℤ (Set.range w) = K := by
  classical
  intro K
  let S := LinearMap.ker Φ.toLinearMap
  letI hd : DiscreteTopology K := ZLattice.comap_discreteTopology ℝ L
    (e := S.subtype) continuous_subtype_val Subtype.val_injective
  refine ⟨fun _ => Iff.rfl, hd, ?_⟩
  obtain ⟨v,hv,hne⟩ := nonzero
  obtain ⟨a,ha⟩ := integral v hv
  let F : E →ₗ[ℝ] E := (Φ v) • LinearMap.id - Φ.toLinearMap.smulRight v
  have hF (x : E) : F x = Φ v • x - Φ x • v := rfl
  let P : E →ₗ[ℝ] S := F.codRestrict S (by
    intro x
    change Φ (F x) = 0
    rw [hF, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self])
  have ht : span ℝ (L : Set E) = ⊤ := IsZLattice.span_top
  have hp : span ℝ (K : Set S) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    have hle : span ℝ (L : Set E) ≤ (span ℝ (K : Set S)).comap P := by
      apply span_le.mpr
      intro y hy
      change P y ∈ span ℝ (K : Set S)
      apply Submodule.subset_span
      change F y ∈ L
      obtain ⟨b,hb⟩ := integral y hy
      rw [hF, ha, hb, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
      exact L.sub_mem (L.smul_mem a hy) (L.smul_mem b hv)
    have hx : P x.val ∈ span ℝ (K : Set S) := hle (by rw [ht]; exact mem_top)
    have he : P x.val = Φ v • x := by
      apply Subtype.ext
      change F x.val = Φ v • x.val
      have hz : Φ x.val = 0 := x.property
      rw [hF,hz,zero_smul,sub_zero]
    rw [he] at hx
    simpa [hne] using (span ℝ (K : Set S)).smul_mem (Φ v)⁻¹ hx
  letI hz : IsZLattice ℝ K := ⟨hp⟩
  refine ⟨hz,?_⟩
  obtain ⟨n,w,u,hw,hs,_⟩ := Q484.Projection.reduced_basis K (Q484.Unnumbered.lattice_finite_balls K)
  obtain ⟨he,_⟩ := Q484.Projection.zbasis K w hw hs
  subst n
  exact ⟨w,hw,hs⟩
end Q484.OneEquation
