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
  let W := LinearMap.ker Φ.toLinearMap
  let K := L.comap (W.subtype.restrictScalars ℤ)
  haveI hd : DiscreteTopology K := ZLattice.comap_discreteTopology ℝ L
    (e := W.subtype) continuous_subtype_val Subtype.val_injective
  obtain ⟨v,hv,hne⟩ := nonzero
  obtain ⟨n,hn⟩ := integral v hv
  let F : E →ₗ[ℝ] E := (Φ v) • LinearMap.id - Φ.toLinearMap.smulRight v
  have hF (x : E) : F x = Φ v • x - Φ x • v := rfl
  let G : E →ₗ[ℝ] W := F.codRestrict W (by
    intro x
    change Φ (F x) = 0
    rw [hF, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self])
  haveI hz : IsZLattice ℝ K := by
    constructor
    apply top_unique
    intro x _
    have hx : (x : E) ∈ span ℝ (L : Set E) := by
      rw [(show span ℝ (L : Set E) = ⊤ from IsZLattice.span_top)]
      trivial
    have hsub : span ℝ (L : Set E) ≤ (span ℝ (K : Set W)).comap G := by
      apply span_le.mpr
      intro y hy
      change G y ∈ span ℝ (K : Set W)
      apply subset_span
      change F y ∈ L
      obtain ⟨m,hm⟩ := integral y hy
      rw [hF, hn, hm, Int.cast_smul_eq_zsmul ℝ, Int.cast_smul_eq_zsmul ℝ]
      exact L.sub_mem (L.smul_mem _ hy) (L.smul_mem _ hv)
    have ht : G (x : E) ∈ span ℝ (K : Set W) := hsub hx
    have he : G (x : E) = Φ v • x := by
      apply Subtype.ext
      change F (x : E) = Φ v • (x : E)
      have hzero : Φ (x : E) = 0 := x.property
      rw [hF, hzero, zero_smul, sub_zero]
    rw [he] at ht
    simpa [smul_smul, hne] using (span ℝ (K : Set W)).smul_mem (Φ v)⁻¹ ht
  obtain ⟨m,w,u,hw,hs,_⟩ := Q484.Projection.reduced_basis K (Q484.Unnumbered.lattice_finite_balls K)
  have hm := (Q484.Projection.zbasis K w hw hs).1
  subst m
  exact ⟨fun _ => Iff.rfl,hd,hz,w,hw,hs⟩
end Q484.OneEquation
