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
  refine ⟨fun _ => Iff.rfl, ?_⟩
  letI hd : DiscreteTopology K := ZLattice.comap_discreteTopology ℝ L
    (e := (LinearMap.ker Φ.toLinearMap).subtype) continuous_subtype_val Subtype.val_injective
  obtain ⟨v,hv,hne⟩ := nonzero
  let P : E →ₗ[ℝ] E := Φ v • LinearMap.id - Φ.toLinearMap.smulRight v
  have he (x : E) : P x = Φ v • x - Φ x • v := rfl
  have hk (x : E) : P x ∈ LinearMap.ker Φ.toLinearMap := by
    change Φ (P x) = 0
    rw [he, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  let Q := P.codRestrict (LinearMap.ker Φ.toLinearMap) hk
  have hspan : span ℝ (K : Set (LinearMap.ker Φ.toLinearMap)) = ⊤ := by
    apply top_unique
    intro x _
    have hx : (x : E) ∈ span ℝ (L : Set E) := by rw [IsZLattice.span_top]; trivial
    have aux : ∀ z ∈ span ℝ (L : Set E), Q z ∈ span ℝ (K : Set (LinearMap.ker Φ.toLinearMap)) := by
      intro z0 hz0
      induction hz0 using Submodule.span_induction with
      | mem z hz =>
        apply Submodule.subset_span
        change P z ∈ L
        obtain ⟨n,hn⟩ := integral v hv
        obtain ⟨m,hm⟩ := integral z hz
        rw [he, hn, hm, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
        exact L.sub_mem (L.smul_mem n hz) (L.smul_mem m hv)
      | zero => rw [map_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul a b _ hb => rw [map_smul]; exact Submodule.smul_mem _ _ hb
    have hh := aux (x : E) hx
    have heq : Q (x : E) = Φ v • x := by
      apply Subtype.ext
      change P x = Φ v • (x : E)
      rw [he, show Φ x = 0 from x.property, zero_smul, sub_zero]
    rw [heq] at hh
    simpa [smul_smul,hne] using Submodule.smul_mem (span ℝ (K : Set (LinearMap.ker Φ.toLinearMap))) (Φ v)⁻¹ hh
  letI hz : IsZLattice ℝ K := ⟨hspan⟩
  obtain ⟨n,w,u,hw,hs,_⟩ := Q484.Projection.reduced_basis K (Q484.Unnumbered.lattice_finite_balls K)
  have hn := (Q484.Projection.zbasis K w hw hs).1
  subst n
  exact ⟨hd,hz,w,hw,hs⟩
end Q484.OneEquation
