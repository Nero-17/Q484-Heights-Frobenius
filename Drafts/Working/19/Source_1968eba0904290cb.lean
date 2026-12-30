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
  let S := LinearMap.ker Φ.toLinearMap
  letI hd : DiscreteTopology K :=
    ZLattice.comap_discreteTopology ℝ L (e := S.subtype)
      continuous_subtype_val Subtype.val_injective
  obtain ⟨v, hv, hv0⟩ := nonzero
  obtain ⟨m, hm⟩ := integral v hv
  let F : E →ₗ[ℝ] E := Φ v • LinearMap.id - Φ.toLinearMap.smulRight v
  have hF (x : E) : F x = Φ v • x - Φ x • v := rfl
  let G : E →ₗ[ℝ] S := F.codRestrict S (by
    intro x
    change Φ (F x) = 0
    rw [hF, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self])
  have hspan : span ℝ (K : Set S) = ⊤ := by
    have hle : span ℝ (L : Set E) ≤ (span ℝ (K : Set S)).comap G := by
      apply span_le.mpr
      intro x hx
      apply show G x ∈ K → G x ∈ span ℝ (K : Set S) from fun h => subset_span h
      change F x ∈ L
      obtain ⟨n, hn⟩ := integral x hx
      rw [hF, hm, hn, Int.cast_smul_eq_zsmul ℝ, Int.cast_smul_eq_zsmul ℝ]
      exact L.sub_mem (L.smul_mem _ hx) (L.smul_mem _ hv)
    rw [IsZLattice.span_top] at hle
    apply top_unique
    intro x _
    have hx : G (x : E) ∈ span ℝ (K : Set S) := hle (show (x : E) ∈ (⊤ : Submodule ℝ E) from trivial)
    have he : G (x : E) = Φ v • x := by
      apply Subtype.ext
      change F (x : E) = Φ v • (x : E)
      have hz : Φ (x : E) = 0 := x.property
      rw [hF, hz, zero_smul, sub_zero]
    rw [he] at hx
    simpa [inv_smul_smul₀ hv0] using (span ℝ (K : Set S)).smul_mem (Φ v)⁻¹ hx
  letI hK : IsZLattice ℝ K := ⟨hspan⟩
  refine ⟨hd, hK, ?_⟩
  obtain ⟨n, w, u, hw, hs, _⟩ :=
    Q484.Projection.reduced_basis K (Q484.Unnumbered.lattice_finite_balls K)
  have he := (Q484.Projection.zbasis K w hw hs).1
  subst n
  exact ⟨w, hw, hs⟩
end Q484.OneEquation
