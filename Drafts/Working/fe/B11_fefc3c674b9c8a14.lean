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
  let S := LinearMap.ker Φ.toLinearMap
  let K := L.comap (S.subtype.restrictScalars ℤ)
  have sat (x : S) : x ∈ K ↔ (x : E) ∈ L := Iff.rfl
  let f : K → L := fun x => ⟨(x.val : E), x.property⟩
  have hf : Continuous f := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hi : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (Subtype.ext (congrArg (fun z : L => (z : E)) hab))
  letI hd : DiscreteTopology K := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hp : f ⁻¹' {f x} = {x} := by ext y; exact hi.eq_iff
    rw [← hp]
    exact (isOpen_discrete _).preimage hf
  refine ⟨sat, hd, ?_⟩
  obtain ⟨v,hv,hv0⟩ := nonzero
  obtain ⟨a,ha⟩ := integral v hv
  have hspan : span ℝ (K : Set S) = ⊤ := by
    let M := span ℝ (K : Set S)
    have hproj (x : E) (hx : x ∈ span ℝ (L : Set E)) :
        Φ v • x - Φ x • v ∈ Submodule.map S.subtype M := by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨b,hb⟩ := integral x hx
        have hk : Φ v • x - Φ x • v ∈ S := by
          change Φ (Φ v • x - Φ x • v) = 0
          rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
        refine ⟨⟨_,hk⟩, subset_span ?_, rfl⟩
        change Φ v • x - Φ x • v ∈ L
        rw [ha, hb, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
        exact L.sub_mem (L.smul_mem a hx) (L.smul_mem b hv)
      | zero => simp
      | add x y _ _ hx hy =>
        rw [map_add, smul_add, add_smul, add_sub_add_comm]
        exact add_mem hx hy
      | smul c x _ hx =>
        rw [map_smul, smul_eq_mul, mul_smul, smul_comm (Φ v) c, ← smul_sub]
        exact Submodule.smul_mem _ c hx
    apply top_unique
    intro x _
    have hp := hproj x (by rw [IsZLattice.span_top]; trivial)
    have hx : Φ (x : E) = 0 := x.property
    rw [hx, zero_smul, sub_zero] at hp
    obtain ⟨y,hy,he⟩ := hp
    have hyx : y = Φ v • x := Subtype.ext he
    rw [hyx] at hy
    have hm := M.smul_mem (Φ v)⁻¹ hy
    rw [inv_smul_smul₀ hv0] at hm
    exact hm
  letI hl : IsZLattice ℝ K := ⟨hspan⟩
  obtain ⟨n,w,_,hw,hs,_⟩ := Q484.Projection.reduced_basis K (Q484.Unnumbered.lattice_finite_balls K)
  have hn := (Q484.Projection.zbasis K w hw hs).1
  subst n
  exact ⟨hl,w,hw,hs⟩

end Q484.OneEquation
