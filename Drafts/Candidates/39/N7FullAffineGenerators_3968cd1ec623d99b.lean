import Q484.Local.HyperplaneChart
import Q484.Projection.TorsorSection
import Q484.Geometry.AmbientCompact
import Q484.Geometry.TotalFinite
namespace Q484.Main
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem n7FullAffineGenerators : ∀ {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    {I : Type} [Fintype I] (f : A.variety.left ⟶ space I K) [IsClosedImmersion f],
    let V := fun i : {i : I // Nonempty (f ⁻¹ᵁ U K i)} =>
      E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i.val)
    ∃ X : ∀ i, Finset Γ(E.total.left,V i), ∀ i,
      IsAffineOpen (V i) ∧
      Function.Surjective (@MvPolynomial.aeval K Γ(E.total.left,V i) {a // a ∈ X i} _ _
        (Q484.Geometry.sectionAlgebra (A := E.total) (V i))
        (Subtype.val : {a // a ∈ X i} → Γ(E.total.left,V i))) := by
  classical
  intro K _ A E I _ f _
  let V := fun i : {i : I // Nonempty (f ⁻¹ᵁ U K i)} =>
    E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i.val)
  have ht : LocallyOfFiniteType E.total.hom := by
    rw [← Over.w E.projection]
    infer_instance
  have proj := Q484.Projection.affineProjection E
  have ha (i) : IsAffineOpen (V i) :=
    (Q484.Local.hyperplane_affine f i.val).preimage E.projection.left
  have ft (i) : Algebra.FiniteType K Γ(E.total.left,V i) := by
    have hf := E.total.hom.finiteType_appLE (isAffineOpen_top _) (ha i) (by simp)
    have hi : (Scheme.ΓSpecIso (.of K)).inv.hom.FiniteType := by
      apply RingHom.FiniteType.of_surjective
      intro a
      refine ⟨(Scheme.ΓSpecIso (.of K)).hom a, ?_⟩
      exact congrArg (fun g : Γ(Spec (.of K), ⊤) ⟶ Γ(Spec (.of K), ⊤) => g a)
        (Scheme.ΓSpecIso (.of K)).hom_inv_id
    exact hf.comp hi
  have gens (i) : ∃ s : Finset Γ(E.total.left,V i),
      Algebra.adjoin K (s : Set Γ(E.total.left,V i)) = ⊤ := by
    obtain ⟨s, hs⟩ := ft i
    exact ⟨s, hs⟩
  choose X hX using gens
  refine ⟨X, fun i => ⟨ha i, ?_⟩⟩
  intro a
  rw [← Set.mem_range, ← AlgHom.coe_range, ← Algebra.adjoin_eq_range, SetLike.mem_coe, hX i]
  apply Algebra.mem_top

end Q484.Main
