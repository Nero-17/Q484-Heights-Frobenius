import N9ChartFamilyRestrictions
import N9ChartFamilySheafCondition
import Q484.Projection.VeroneseTransition

open CategoryTheory AlgebraicGeometry MvPolynomial Q484.Projection.ProjectiveChart
open scoped Classical
set_option backward.isDefEq.respectTransparency false in
theorem Q484.Local.n9ChartFamilyIsSheaf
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
    ∃ F : TopCat.Presheaf (Type 0) R,
      F.IsSheaf ∧ ∃ e : ∀ W : R.Opens, F.obj (Opposite.op W) ≃ M W,
        ∀ {W U : R.Opens} (h : U ≤ W) (s : F.obj (Opposite.op W)) (i : I),
          (e U (F.map (homOfLE h).op s)).val i =
            res (inf_le_inf_right (V i) h) ((e W s).val i) := by
  intro V c res M
  obtain ⟨restrict, hr, hid, hcomp, _⟩ := Q484.Local.n9ChartFamilyRestrictions G
  let F : TopCat.Presheaf (Type 0) R :=
    { obj := fun W => M W.unop
      map := fun {_ _} g => ↾fun s => restrict g.unop.le s
      map_id := by
        intro W
        ext s : 1
        exact hid W.unop s
      map_comp := by
        intro W U T g k
        ext s : 1
        exact (hcomp g.unop.le k.unop.le s).symm }
  refine ⟨F, ?_, fun W => Equiv.refl (M W), ?_⟩
  · apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types F).mpr
    intro A O s hs
    exact Q484.Local.n9ChartFamilySheafCondition G (@restrict) hr
      (⨆ a, O a) O (fun a => le_iSup O a) le_rfl s (fun a b => hs a b)
  · intro W U h s i
    exact hr h s i
