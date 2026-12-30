import Mathlib

open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false in
theorem Q484.Local.n9StalkChartPull :
open CategoryTheory AlgebraicGeometry in
∀ {R P : Scheme.{0}} (G : R ⟶ P) (η : R) (U : P.Opens)
    (hη : η ∈ G ⁻¹ᵁ U),
    let u := R.fromSpecStalk η ≫ G
    ∃ htop : u ⁻¹ᵁ U = ⊤, ∀ s : P.presheaf.obj (Opposite.op U),
      (Scheme.ΓSpecIso (R.presheaf.stalk η)).hom
        ((u.appLE U ⊤ htop.ge).hom s) =
      (R.presheaf.germ (G ⁻¹ᵁ U) η hη).hom ((G.app U).hom s) := by
  intro R P G η U hη
  have ht : (R.fromSpecStalk η) ⁻¹ᵁ (G ⁻¹ᵁ U) = ⊤ := by
    apply Scheme.preimage_eq_top_of_closedPoint_mem
    rw [Scheme.fromSpecStalk_closedPoint]
    exact hη
  refine ⟨ht, ?_⟩
  intro s
  have he := Scheme.Hom.appLE_comp_appLE (R.fromSpecStalk η) G U (G ⁻¹ᵁ U) ⊤ le_rfl ht.ge
  rw [Scheme.Hom.appLE_eq_app] at he
  have hmap : (R.fromSpecStalk η).appLE (G ⁻¹ᵁ U) ⊤ ht.ge =
      R.presheaf.germ (G ⁻¹ᵁ U) η hη ≫ (Scheme.ΓSpecIso (R.presheaf.stalk η)).inv := by
    rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app hη, Category.assoc,
      Category.assoc, ← Functor.map_comp]
    have hcomp : (homOfLE (le_top : (R.fromSpecStalk η) ⁻¹ᵁ (G ⁻¹ᵁ U) ≤ ⊤)).op ≫
        (homOfLE ht.ge).op = 𝟙 _ := Subsingleton.elim _ _
    rw [hcomp, Functor.map_id, Category.comp_id]
  rw [hmap] at he
  have h := congrArg (fun f : Γ(P, U) ⟶ Γ(Spec (R.presheaf.stalk η), ⊤) =>
    f ≫ (Scheme.ΓSpecIso (R.presheaf.stalk η)).hom) he.symm
  dsimp only at h
  rw [Category.assoc (G.app U), Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  exact ConcreteCategory.congr_hom h s
