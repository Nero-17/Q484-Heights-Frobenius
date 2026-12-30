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
  let U := LinearMap.ker Φ.toLinearMap
  haveI hd : DiscreteTopology K := ZLattice.comap_discreteTopology ℝ L (e := U.subtype) U.subtype.continuous_of_finiteDimensional U.subtype_injective
  obtain ⟨v, hv, hne⟩ := nonzero
  obtain ⟨n, hn⟩ := integral v hv
  let p : E →ₗ[ℝ] E := (n : ℝ) • LinearMap.id - Φ.toLinearMap.smulRight v
  have he (x : E) : p x = (n : ℝ) • x - Φ x • v := rfl
  have hk (x : E) : p x ∈ U := by
    change Φ (p x) = 0
    rw [he, map_sub, map_smul, map_smul, hn, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  let q := p.codRestrict U hk
  haveI hz : IsZLattice ℝ K := by
    constructor
    apply top_unique
    intro x _
    have hx : (x : E) ∈ span ℝ (L : Set E) := by rw [IsZLattice.span_top]; trivial
    have hq : q (x : E) ∈ span ℝ (K : Set U) := by
      change (x : E) ∈ (span ℝ (K : Set U)).comap q
      refine (span_le.mpr ?_ : span ℝ (L : Set E) ≤ (span ℝ (K : Set U)).comap q) hx
      intro y hy
      apply subset_span
      change p y ∈ L
      obtain ⟨m, hm⟩ := integral y hy
      rw [he, hm, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
      exact L.sub_mem (L.smul_mem n hy) (L.smul_mem m hv)
    have hqx : q (x : E) = Φ v • x := by
      apply Subtype.ext
      change p x = Φ v • (x : E)
      have hx0 : Φ x = 0 := x.property
      rw [he, hx0, zero_smul, sub_zero, hn]
    rw [hqx] at hq
    simpa [smul_smul, hne] using (span ℝ (K : Set U)).smul_mem (Φ v)⁻¹ hq
  refine ⟨fun _ => Iff.rfl, hd, hz, ?_⟩
  obtain ⟨d, w, u, hw, hs, _⟩ := Q484.Projection.reduced_basis K (Q484.Unnumbered.lattice_finite_balls K)
  have eq := (Q484.Projection.zbasis K w hw hs).1
  subst d
  exact ⟨w, hw, hs⟩
end Q484.OneEquation
