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
  obtain ⟨v, hv, hnv⟩ := nonzero
  obtain ⟨a, ha⟩ := integral v hv
  let p : E →ₗ[ℝ] S :=
    { toFun := fun x => ⟨Φ v • x - Φ x • v, by
        change Φ (Φ v • x - Φ x • v) = 0
        rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]⟩
      map_addQQ := by
        intro x y
        apply Subtype.ext
        change Φ v • (x+y) - Φ (x+y) • v = (Φ v • x - Φ x • v) + (Φ v • y - Φ y • v)
        rw [map_add, smul_add, add_smul]
        abel
      map_smulQQ := by
        intro c x
        apply Subtype.ext
        change Φ v • (c • x) - Φ (c • x) • v = c • (Φ v • x - Φ x • v)
        rw [map_smul, smul_sub, smul_comm (Φ v) c, smul_eq_mul, mul_smul] }
  have hi : Set.image p (L : Set E) ⊆ (K : Set S) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨b, hb⟩ := integral x hx
    change Φ v • x - Φ x • v ∈ L
    rw [ha, hb, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    exact L.sub_mem (L.smul_mem a hx) (L.smul_mem b hv)
  have hs : Function.Surjective p := by
    intro y
    refine ⟨(Φ v)⁻¹ • (y : E), ?_⟩
    apply Subtype.ext
    change Φ v • ((Φ v)⁻¹ • (y : E)) - Φ ((Φ v)⁻¹ • (y : E)) • v = (y : E)
    have hy : Φ (y : E) = 0 := y.property
    rw [map_smul, hy, smul_zero, zero_smul, sub_zero, smul_inv_smul₀ hnv]
  have htop : span ℝ (K : Set S) = ⊤ := by
    apply top_unique
    have hn := Submodule.span_mono (R := ℝ) hi
    rw [← Submodule.map_span, IsZLattice.span_top, Submodule.map_top, LinearMap.range_eq_top.mpr hs] at hn
    exact hn
  letI hK : IsZLattice ℝ K := ⟨htop⟩
  letI : Module.Free ℤ K := ZLattice.module_free ℝ K
  letI : Module.Finite ℤ K := ZLattice.module_finite ℝ K
  let b := (Module.finBasis ℤ K).reindex (finCongr (ZLattice.rank ℝ K))
  exact ⟨hK, b.ofZLatticeBasis ℝ K, (b.ofZLatticeBasis ℝ K).linearIndependent,
    b.ofZLatticeBasis_span ℝ K⟩

end Q484.OneEquation
