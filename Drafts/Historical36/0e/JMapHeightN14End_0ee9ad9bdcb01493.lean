import Q484.Mixed.Endomorphism
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
noncomputable section
variable {K : Type} [Field K] (A : AbelianVariety K) (T : Type)
    (f : productScheme A T ⟶ productScheme A T)

def n14_action (L : Type) [Field L] [Algebra K L] (x : productPoints A T L) :=
  (productSchemePoints A T L).symm (productSchemePoints A T L x ≫ f)

private theorem n14_components (g : ProductEnd A T) :
      ∀ (L : Type) [Field L] [Algebra K L] (x : productPoints A T L),
        productSchemePoints A T L x ≫ g.morphism ≫ Limits.prod.fst = (g.blocks.eval x).1.toMul ∧
        productSchemePoints A T L x ≫ g.morphism ≫ Limits.prod.snd =
          schemeTorusPoints K L T (g.blocks.eval x).2.toMul ∧
        ∀ h : ProductEnd A T, h.morphism = g.morphism → h.points L x = g.blocks.eval x := by
  intro L _ _ x
  rw [g.blocks_eval]
  refine ⟨g.fst L x,g.snd L x,?_⟩
  intro h he
  apply (productSchemePoints A T L).injective
  rw [← h.eval,← g.eval,he]

set_option maxHeartbeats 4200000 in
theorem n14_product_end
    (add : ∀ (L : Type) [Field L] [Algebra K L] (x y : productPoints A T L),
      n14_action A T f L (x + y) = n14_action A T f L x + n14_action A T f L y) :
    ∃ g : ProductEnd A T, g.morphism = f ∧
      ∀ (L : Type) [Field L] [Algebra K L] (x : productPoints A T L),
        productSchemePoints A T L x ≫ f ≫ Limits.prod.fst = (g.blocks.eval x).1.toMul ∧
        productSchemePoints A T L x ≫ f ≫ Limits.prod.snd =
          schemeTorusPoints K L T (g.blocks.eval x).2.toMul ∧
        ∀ h : ProductEnd A T, h.morphism = f → h.points L x = g.blocks.eval x := by
  let g : ProductEnd A T := {
    morphism := f
    points := fun L _ _ => {
      toFun := n14_action A T f L
      map_add' := add L
      map_zero' := by
        have h := add L 0 0
        rw [zero_add] at h
        exact add_left_cancel ((add_zero (n14_action A T f L 0)).trans h) }
    eval := by
      intro L _ _ x
      exact ((productSchemePoints A T L).apply_symm_apply _).symm }
  exact ⟨g,rfl,n14_components A T g⟩

#print axioms n14_product_end
end
end Q484.Mixed
