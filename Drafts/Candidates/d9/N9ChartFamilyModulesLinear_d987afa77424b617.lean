import Mathlib
import N9ChartFamilyRestrictions
import N9ChartFamilyAdditive
import N9ChartFamilySheafCondition
import Q484.Projection.VeroneseTransition

open CategoryTheory AlgebraicGeometry MvPolynomial Q484.Projection.ProjectiveChart
open scoped Classical
set_option backward.isDefEq.respectTransparency false in
theorem Q484.Local.n9ChartFamilyModulesLinear
    {I L : Type} [Field L] {R : Scheme.{0}} (G : R ⟶ space I L) :
    let V := fun i : I => G ⁻¹ᵁ U L i
    let c := fun (i j : I) => (G.app (U L i)).hom
      (chartEquiv L i (specialize L i (X j)))
    let res := fun {A B : R.Opens} (h : A ≤ B) => (R.presheaf.map (homOfLE h).op).hom
    let M := fun W : R.Opens => {s : ∀ i, Γ(R, W ⊓ V i) //
      ∀ i j : I, res (show W ⊓ V i ⊓ V j ≤ W ⊓ V i from inf_le_left) (s i) =
        res (inf_le_left.trans inf_le_right : W ⊓ V i ⊓ V j ≤ V i) (c i j) *
        res (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
          W ⊓ V i ⊓ V j ≤ W ⊓ V j) (s j)}
    ∃ F : R.Modules,
      ∃ e : ∀ W : R.Opens,
        ((show SheafOfModules.{0} R.ringCatSheaf from F).val.obj (Opposite.op W)) ≃ M W,
      (∀ {W U : R.Opens} (h : U ≤ W)
        (s : (show SheafOfModules.{0} R.ringCatSheaf from F).val.obj (Opposite.op W)) (i : I),
        (e U (((show SheafOfModules.{0} R.ringCatSheaf from F).val.presheaf.map
          (homOfLE h).op) s)).val i = res (inf_le_inf_right (V i) h) ((e W s).val i)) ∧
      (∀ (W : R.Opens)
        (s t : (show SheafOfModules.{0} R.ringCatSheaf from F).val.obj (Opposite.op W))
        (i : I), (e W (s + t)).val i = (e W s).val i + (e W t).val i) ∧
      (∀ (W : R.Opens) (r : R.ringCatSheaf.obj.obj (Opposite.op W))
        (s : (show SheafOfModules.{0} R.ringCatSheaf from F).val.obj (Opposite.op W))
        (i : I), (e W (r • s)).val i =
          res (inf_le_left : W ⊓ V i ≤ W) r * (e W s).val i) := by
  intro V c res M
  obtain ⟨restrict, hr, hid, hcomp, hscalar⟩ := Q484.Local.n9ChartFamilyRestrictions G
  obtain ⟨hz, ha, hs, hadd⟩ := Q484.Local.n9ChartFamilyAdditive G
  let D := fun W : R.Opens =>
    letI act : ∀ i : I, Module Γ(R,W) Γ(R,W ⊓ V i) :=
      fun i => Module.compHom _ (res (inf_le_left : W ⊓ V i ≤ W))
    (show Submodule Γ(R,W) (∀ i, Γ(R,W ⊓ V i)) from
      { carrier := {s | ∀ i j : I, res (show W ⊓ V i ⊓ V j ≤ W ⊓ V i from inf_le_left) (s i) =
            res (inf_le_left.trans inf_le_right : W ⊓ V i ⊓ V j ≤ V i) (c i j) *
            res (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
              W ⊓ V i ⊓ V j ≤ W ⊓ V j) (s j)}
        zero_mem' := by
          obtain ⟨z, he⟩ := hz W
          have h : z.val = 0 := funext he
          exact h ▸ z.property
        add_mem' := by
          intro s t h t'
          obtain ⟨u, he⟩ := ha W ⟨s,h⟩ ⟨t,t'⟩
          have eq : u.val = s + t := funext he
          exact eq ▸ u.property
        smul_mem' := by
          intro r s h
          obtain ⟨u, he⟩ := hs W ⟨s,h⟩ r
          have eq : u.val = r • s := funext he
          exact eq ▸ u.property })
  let A : R.Opensᵒᵖ ⥤ Ab.{0} :=
    { obj := fun W => AddCommGrpCat.of ↥(D W.unop)
      map := fun {W U} f => AddCommGrpCat.ofHom
        (show ↥(D W.unop) →+ ↥(D U.unop) from
          { toFun := fun s => restrict f.unop.le s
            map_zero' := by
              apply Subtype.ext
              funext i
              exact (hr f.unop.le (0 : ↥(D W.unop)) i).trans (map_zero _)
            map_add' := by
              intro s t
              apply Subtype.ext
              funext i
              exact (hr f.unop.le (s + t) i).trans ((hadd f.unop.le s t i).trans
                (congrArg₂ (· + ·) (hr f.unop.le s i).symm (hr f.unop.le t i).symm)) })
      map_id := by
        intro W
        ext s : 1
        exact hid W.unop s
      map_comp := by
        intro W U T f g
        ext s : 1
        exact (hcomp f.unop.le g.unop.le s).symm }
  letI mods : ∀ W, Module (R.ringCatSheaf.obj.obj W) (A.obj W) :=
    fun W => inferInstanceAs (Module Γ(R,W.unop) ↥(D W.unop))
  have hsmul : ∀ ⦃W U : R.Opensᵒᵖ⦄ (f : W ⟶ U) (r : R.ringCatSheaf.obj.obj W)
      (s : A.obj W), A.map f (r • s) = R.ringCatSheaf.obj.map f r • A.map f s := by
    intro W U f r s
    apply Subtype.ext
    funext i
    exact (hr f.unop.le (r • s) i).trans (hscalar f.unop.le s r i)
  let N := PresheafOfModules.ofPresheaf (R := R.ringCatSheaf.obj) A hsmul
  have hA : CategoryTheory.Presheaf.IsSheaf
      (TopologicalSpace.Opens.grothendieckTopology R) A := by
    apply (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget
      (A' := Ab.{0}) _ A (forget _)).mpr
    let F : TopCat.Presheaf (Type 0) R := A ⋙ forget _
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types F).mpr
    intro J O s h
    exact Q484.Local.n9ChartFamilySheafCondition G (@restrict) hr
      (⨆ i, O i) O (fun i => le_iSup O i) le_rfl s (fun i j => h i j)
  exact ⟨(show SheafOfModules.{0} R.ringCatSheaf from ⟨N,hA⟩),
    fun W => Equiv.refl (M W), fun _ _ h s i => hr h s i,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
