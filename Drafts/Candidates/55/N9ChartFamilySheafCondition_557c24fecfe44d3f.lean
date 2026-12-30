import N9ChartFamilyUniqueGluing
import Q484.Projection.VeroneseTransition

open CategoryTheory AlgebraicGeometry MvPolynomial Q484.Projection.ProjectiveChart
open scoped Classical
set_option backward.isDefEq.respectTransparency false in
theorem Q484.Local.n9ChartFamilySheafCondition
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
    ∀ (restrict : ∀ {W U : R.Opens}, U ≤ W → M W → M U),
    (∀ {W U : R.Opens} (h : U ≤ W) (s : M W) (i : I),
      (restrict h s).val i = res (inf_le_inf_right (V i) h) (s.val i)) →
    ∀ {A : Type} (W : R.Opens) (O : A → R.Opens) (hw : ∀ a, O a ≤ W)
      (hc : W ≤ ⨆ a, O a) (s : ∀ a, M (O a)),
      (∀ a b, restrict (inf_le_left : O a ⊓ O b ≤ O a) (s a) =
        restrict (inf_le_right : O a ⊓ O b ≤ O b) (s b)) →
      ∃! t : M W, ∀ a, restrict (hw a) t = s a := by
  intro V c res M restrict hr A W O hw hc s h
  have comp {D E F : R.Opens} (h : D ≤ E) (k : E ≤ F) (x : Γ(R, F)) :
      res h (res k x) = res (h.trans k) x := by
    change (R.presheaf.map (homOfLE k).op ≫ R.presheaf.map (homOfLE h).op).hom x = _
    rw [← Functor.map_comp]
    rfl
  have compat (i : I) :
      R.presheaf.IsCompatible (fun a => O a ⊓ V i) (fun a => (s a).val i) := by
    intro a b
    have he := congrArg (fun v : M (O a ⊓ O b) => v.val i) (h a b)
    change (restrict (inf_le_left : O a ⊓ O b ≤ O a) (s a)).val i =
      (restrict (inf_le_right : O a ⊓ O b ≤ O b) (s b)).val i at he
    rw [hr, hr] at he
    have sub : (O a ⊓ V i) ⊓ (O b ⊓ V i) ≤ O a ⊓ O b ⊓ V i :=
      le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
        (inf_le_left.trans inf_le_right)
    have heq := congrArg (res sub) he
    rw [comp, comp] at heq
    exact heq
  obtain ⟨t, ht, hu⟩ := Q484.Local.n9ChartFamilyUniqueGluing G W O hw hc s compat
  refine ⟨t, ?_, ?_⟩
  · intro a
    apply Subtype.ext
    funext i
    exact (hr (hw a) t i).trans (ht a i)
  · intro y hy
    apply hu
    intro a i
    exact (hr (hw a) y i).symm.trans (congrArg (fun v : M (O a) => v.val i) (hy a))
