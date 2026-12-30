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
  intro K
  refine ⟨fun x => Iff.rfl, ?_⟩
  let S := LinearMap.ker Φ.toLinearMap
  letI hd : DiscreteTopology K := ZLattice.comap_discreteTopology ℝ L (e := S.subtype) (by fun_prop) S.subtype_injective
  obtain ⟨v, hv, hn⟩ := nonzero
  obtain ⟨m, hm⟩ := integral v hv
  let p : E →ₗ[ℝ] S := ((Φ v) • LinearMap.id - Φ.toLinearMap.smulRight v : E →ₗ[ℝ] E).codRestrict S (by
    intro x
    change Φ (Φ v • x - Φ x • v) = 0
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self])
  have hspan : span ℝ (K : Set S) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    have hmem : (x:E) ∈ span ℝ (L : Set E) := by rw [IsZLattice.span_top]; trivial
    have hp : p (x:E) ∈ span ℝ (K : Set S) := by
      refine Submodule.span_induction (p := fun y _ => p y ∈ span ℝ (K : Set S)) ?_ ?_ ?_ ?_ hmem
      · intro y hy
        apply subset_span
        change Φ v • y - Φ y • v ∈ L
        obtain ⟨n, he⟩ := integral y hy
        rw [hm, he, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
        exact L.sub_mem (L.smul_mem _ hy) (L.smul_mem _ hv)
      · simp
      · intro a b _ _ ha hb
        rw [map_add]
        exact add_mem ha hb
      · intro a b _ hb
        rw [map_smul]
        exact smul_mem _ _ hb
    have he : p (x:E) = Φ v • x := by
      apply Subtype.ext
      change Φ v • (x:E) - Φ (x:E) • v = Φ v • (x:E)
      have hz : Φ (x:E) = 0 := x.property
      rw [hz, zero_smul, sub_zero]
    rw [he] at hp
    simpa [smul_smul, hn] using (span ℝ (K : Set S)).smul_mem (Φ v)⁻¹ hp
  letI hz : IsZLattice ℝ K := ⟨hspan⟩
  refine ⟨hd, hz, ?_⟩
  obtain ⟨n, w, _, hw, hs, _⟩ := Q484.Projection.reduced_basis K (Q484.Unnumbered.lattice_finite_balls K)
  have he := (Q484.Projection.zbasis K w hw hs).1
  subst n
  exact ⟨w, hw, hs⟩
end Q484.OneEquation
