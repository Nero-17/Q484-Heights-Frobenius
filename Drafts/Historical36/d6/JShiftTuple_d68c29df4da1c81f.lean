import Q484.Rank.ComponentDense
import Q484.Rank.TupleAllPlaces

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] schemePointZariski

/-- The tuple's image is the intersection of all closed subgroups containing
some positive multiple. No separate choice of a minimal subgroup is needed. -/
theorem tuple_image_iff_all_closed_multiples
    {K J : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [Fintype J] {A : AbelianVariety K} {x : J → A.points}
    (F : FamilyGeometry A x) (y : F.P.points) :
    y ∈ (F.B.trivialExtension.pointMap F.P.trivialExtension F.f).range ↔
    ∀ H : AddSubgroup F.P.points, IsClosed (H : Set F.P.points) →
      ∀ m : ℕ, 0 < m → m • F.point ∈ H → y ∈ H := by
  constructor
  · intro hy H hc m hm hx
    rw [F.image] at hy
    have h := component_subset_multiple (pointTranslation_continuous F.P.variety)
      (pointNegation_continuous F.P.variety) F.point hm hy
    refine closure_minimal (s := (AddSubgroup.zmultiples (m • F.point) : Set F.P.points))
      ?_ hc h
    intro t ht
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ht
    exact H.zsmul_mem hx k
  · intro h
    obtain ⟨a,z,ha,hz,_⟩ := component_variety_dense F.P F.B F.f F.point F.image
    refine h _ ?_ a ha ⟨z,hz⟩
    rw [F.image]
    exact isClosed_connectedComponent

end
end Q484.Rank
