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
  have hd : DiscreteTopology K := ZLattice.comap_discreteTopology ℝ L (e := S.subtype) (continuous_subtype_val) Subtype.val_injective
  refine ⟨fun _ => Iff.rfl, hd, ?_⟩
  obtain ⟨v, hv, hn⟩ := nonzero
  let p : E →ₗ[ℝ] E := Φ v • LinearMap.id - Φ.toLinearMap.smulRight v
  have hp (x : E) : p x = Φ v • x - Φ x • v := rfl
  let q : E →ₗ[ℝ] S := p.codRestrict S (by
    intro x
    change Φ (p x) = 0
    rw [hp, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self])
  have hq (x : E) (hx : x ∈ L) : q x ∈ K := by
    change p x ∈ L
    obtain ⟨a, ha⟩ := integral v hv
    obtain ⟨b, hb⟩ := integral x hx
    rw [hp, ha, hb, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    exact L.sub_mem (L.smul_mem a hx) (L.smul_mem b hv)
  have hs : span ℝ (K : Set S) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    have hl : (x : E) ∈ span ℝ (L : Set E) := by rw [IsZLattice.span_top]; trivial
    have hle : span ℝ (L : Set E) ≤ (span ℝ (K : Set S)).comap q := by
      apply span_le.mpr
      intro z hz
      exact subset_span (hq z hz)
    have hh : q (x : E) ∈ span ℝ (K : Set S) := hle hl
    have he : q (x : E) = Φ v • x := by
      apply Subtype.ext
      change p (x : E) = Φ v • (x : E)
      have hx : Φ (x : E) = 0 := x.property
      rw [hp, hx, zero_smul, sub_zero]
    rw [he] at hh
    simpa [inv_smul_smul₀ hn] using (span ℝ (K : Set S)).smul_mem (Φ v)⁻¹ hh
  have hz : IsZLattice ℝ K := ⟨hs⟩
  refine ⟨hz, ?_⟩
  obtain ⟨n, w, _, hw, he, _⟩ := Q484.Projection.reduced_basis K (Q484.Unnumbered.lattice_finite_balls K)
  have hn' := (Q484.Projection.zbasis K w hw he).1
  subst n
  exact ⟨w, hw, he⟩
end Q484.OneEquation
