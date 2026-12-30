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
  letI hd : DiscreteTopology K := ZLattice.comap_discreteTopology ℝ L (e := S.subtype) continuous_subtype_val Subtype.val_injective
  obtain ⟨v,hv,hv0⟩ := nonzero
  obtain ⟨n,hn⟩ := integral v hv
  let P : E →ₗ[ℝ] E := Φ v • LinearMap.id - Φ.toLinearMap.smulRight v
  have he (x : E) : P x = Φ v • x - Φ x • v := rfl
  let U := (span ℝ (K : Set S)).map S.subtype
  have hall (x : E) : P x ∈ U := by
    have hx : x ∈ span ℝ (L : Set E) := by rw [IsZLattice.span_top ℝ L]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨m,hm⟩ := integral y hy
      have hk : P y ∈ S := by
        change Φ (P y) = 0
        rw [he, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
      refine ⟨⟨P y,hk⟩, subset_span ?_, rfl⟩
      change P y ∈ L
      rw [he, hn, hm, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
      exact L.sub_mem (L.smul_mem n hy) (L.smul_mem m hv)
    | zero => rw [map_zero]; exact U.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact U.add_mem ha hb
    | smul a b _ hb => rw [map_smul]; exact U.smul_mem a hb
  haveI hz : IsZLattice ℝ K := by
    constructor
    apply eq_top_iff.mpr
    intro x _
    have hx : Φ x = 0 := x.property
    have h := U.smul_mem (Φ v)⁻¹ (hall x)
    rw [he, hx, zero_smul, sub_zero, inv_smul_smul₀ hv0] at h
    obtain ⟨y,hy,heq⟩ := h
    exact (show y = x from Subtype.ext heq) ▸ hy
  refine ⟨fun x => Iff.rfl, hd, hz, ?_⟩
  obtain ⟨d,w,u,hw,hs,_⟩ := Q484.Projection.reduced_basis K (Q484.Unnumbered.lattice_finite_balls K)
  obtain ⟨h,_⟩ := Q484.Projection.zbasis K w hw hs
  subst d
  exact ⟨w,hw,hs⟩
end Q484.OneEquation
