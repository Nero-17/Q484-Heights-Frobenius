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
  letI hd : DiscreteTopology K := ZLattice.comap_discreteTopology ℝ L
    (e := S.subtype) continuous_subtype_val Subtype.val_injective
  obtain ⟨v,hv,hne⟩ := nonzero
  obtain ⟨a,ha⟩ := integral v hv
  let p : E →ₗ[ℝ] S :=
    { toFun := fun x => ⟨Φ v • x - Φ x • v, by
        change Φ (Φ v • x - Φ x • v) = 0
        simp [mul_comm]⟩
      map_add' := by intros; apply Subtype.ext; simp [smul_add, add_smul]; abel
      map_smul' := by intros; apply Subtype.ext; simp [smul_sub, smul_smul, mul_comm] }
  have hs : Function.Surjective p := by
    intro x
    refine ⟨(Φ v)⁻¹ • (x:E), ?_⟩
    have hx : Φ (x:E) = 0 := x.property
    apply Subtype.ext
    change Φ v • ((Φ v)⁻¹ • (x:E)) - Φ ((Φ v)⁻¹ • (x:E)) • v = (x:E)
    rw [smul_inv_smul₀ hne, map_smul, hx, smul_zero, zero_smul, sub_zero]
  have hspan : span ℝ (K : Set S) = ⊤ := by
    apply top_unique
    have hh : (⊤ : Submodule ℝ S) = (span ℝ (L : Set E)).map p := by
      rw [IsZLattice.span_top, Submodule.map_top, LinearMap.range_eq_top.mpr hs]
    rw [hh, Submodule.map_span]
    apply span_mono
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨b,hb⟩ := integral x hx
    change Φ v • x - Φ x • v ∈ L
    rw [ha,hb,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul]
    exact L.sub_mem (L.smul_mem a hx) (L.smul_mem b hv)
  letI hz : IsZLattice ℝ K := ⟨hspan⟩
  refine ⟨hd,hz,?_⟩
  obtain ⟨n,w,u,hw,he,_⟩ := Q484.Projection.reduced_basis K (Q484.Unnumbered.lattice_finite_balls K)
  have eqn := (Q484.Projection.zbasis K w hw he).1
  subst n
  exact ⟨w,hw,he⟩
end Q484.OneEquation
