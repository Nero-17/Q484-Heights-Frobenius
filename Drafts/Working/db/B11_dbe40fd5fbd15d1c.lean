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
  have sat (x : S) : x ∈ K ↔ (x : E) ∈ L := Iff.rfl
  refine ⟨sat, ?_⟩
  let ι : K → L := fun x => ⟨x.val.val, (sat x.val).mp x.property⟩
  have hi : Function.Injective ι := by
    intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun a : L => (a : E)) h))
  have hc : Continuous ι := by
    exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hd : DiscreteTopology K := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have he : ({x} : Set K) = ι ⁻¹' {ι x} := by
      ext y
      exact (hi.eq_iff).symm
    rw [he]
    exact (isOpen_discrete _).preimage hc
  refine ⟨hd, ?_⟩
  obtain ⟨v, hv, hnv⟩ := nonzero
  obtain ⟨n, hn⟩ := integral v hv
  have hspan : span ℝ (L : Set E) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (Q484.Unnumbered.lattice_span_finrank L)
  let P : E →ₗ[ℝ] E :=
    Φ v • LinearMap.id - Φ.toLinearMap.smulRight v
  have hp (x : E) : P x = Φ v • x - Φ x • v := rfl
  have hp0 (x : E) : P x ∈ S := by
    change Φ (P x) = 0
    rw [hp, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  let F := P.codRestrict S hp0
  have hs : span ℝ (K : Set S) = ⊤ := by
    have hle : span ℝ (L : Set E) ≤ (span ℝ (K : Set S)).comap F := by
      apply span_le.mpr
      intro x hx
      obtain ⟨m, hm⟩ := integral x hx
      change F x ∈ span ℝ (K : Set S)
      apply subset_span
      apply (sat _).mpr
      change P x ∈ L
      rw [hp, hn, hm, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
      exact L.sub_mem (L.smul_mem n hx) (L.smul_mem m hv)
    rw [hspan] at hle
    apply eq_top_iff.mpr
    intro y _
    have hy : F y ∈ span ℝ (K : Set S) := hle (show (y : E) ∈ (⊤ : Submodule ℝ E) from trivial)
    have he : F y = Φ v • y := by
      apply Subtype.ext
      change P y = Φ v • (y : E)
      rw [hp, show Φ y = 0 from y.property, zero_smul, sub_zero]
    rw [he] at hy
    simpa [smul_smul, hnv] using (span ℝ (K : Set S)).smul_mem (Φ v)⁻¹ hy
  have : IsZLattice ℝ K := ⟨hs⟩
  refine ⟨inferInstance, ?_⟩
  obtain ⟨d, w, _, hw, hK, _⟩ := Q484.Projection.reduced_basis K
    (Q484.Unnumbered.lattice_finite_balls K)
  have he := (Q484.Projection.zbasis K w hw hK).1
  subst d
  exact ⟨w, hw, hK⟩

end Q484.OneEquation
