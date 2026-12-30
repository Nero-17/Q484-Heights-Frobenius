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
  let K := L.comap ((LinearMap.ker Φ.toLinearMap).subtype.restrictScalars ℤ)
  refine ⟨fun _ => Iff.rfl, ?_⟩
  let f : K → L := fun x => ⟨x.val.val, x.property⟩
  have hf : Continuous f := by
    exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun z : L => (z : E)) h))
  haveI hd : DiscreteTopology K := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have h := (isOpen_discrete ({f x} : Set L)).preimage hf
    convert h using 1
    ext y
    exact hi.eq_iff.symm
  obtain ⟨v, hv, hn⟩ := nonzero
  obtain ⟨m, hm⟩ := integral v hv
  let P : E →ₗ[ℝ] LinearMap.ker Φ.toLinearMap :=
    ((Φ v) • (LinearMap.id : E →ₗ[ℝ] E) - Φ.toLinearMap.smulRight v).codRestrict
      (LinearMap.ker Φ.toLinearMap) (by
        intro x
        change Φ (Φ v • x - Φ x • v) = 0
        rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self])
  have hmap : (⊤ : Submodule ℝ E) ≤ (span ℝ (K : Set (LinearMap.ker Φ.toLinearMap))).comap P := by
    rw [← (show span ℝ (L : Set E) = ⊤ from IsZLattice.span_top)]
    apply span_le.mpr
    intro x hx
    obtain ⟨a, ha⟩ := integral x hx
    apply Submodule.subset_span (R := ℝ) (s := (K : Set (LinearMap.ker Φ.toLinearMap))) (x := P x)
    change Φ v • x - Φ x • v ∈ L
    rw [hm, ha, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    exact L.sub_mem (L.smul_mem m hx) (L.smul_mem a hv)
  haveI hK : IsZLattice ℝ K := by
    constructor
    apply top_unique
    intro x _
    have hmem : P (x : E) ∈ span ℝ (K : Set (LinearMap.ker Φ.toLinearMap)) :=
      hmap (Submodule.mem_top (x := (x : E)))
    have he : P (x : E) = Φ v • x := by
      apply Subtype.ext
      change Φ v • (x : E) - Φ (x : E) • v = Φ v • (x : E)
      rw [show Φ (x : E) = 0 from x.property, zero_smul, sub_zero]
    rw [he] at hmem
    simpa [smul_smul, hn] using Submodule.smul_mem (span ℝ (K : Set (LinearMap.ker Φ.toLinearMap))) (Φ v)⁻¹ hmem
  refine ⟨hd, hK, ?_⟩
  obtain ⟨n, w, _, hw, hs, _⟩ := Q484.Projection.reduced_basis K (Q484.Unnumbered.lattice_finite_balls K)
  have he := (Q484.Projection.zbasis K w hw hs).1
  subst n
  exact ⟨w, hw, hs⟩

end Q484.OneEquation
