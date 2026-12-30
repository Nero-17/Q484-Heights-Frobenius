import Q484.Projection.VeroneseTransition

open CategoryTheory AlgebraicGeometry MvPolynomial Q484.Projection.ProjectiveChart
open scoped Classical
set_option backward.isDefEq.respectTransparency false in
theorem Q484.Local.n9ChartFamilyUniqueGluing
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
    ∀ {A : Type} (W : R.Opens) (O : A → R.Opens) (hw : ∀ a, O a ≤ W)
      (hc : W ≤ ⨆ a, O a) (s : ∀ a, M (O a)),
      (∀ i : I, R.presheaf.IsCompatible (fun a => O a ⊓ V i) (fun a => (s a).val i)) →
      ∃! t : M W, ∀ a i, res (inf_le_inf_right (V i) (hw a)) (t.val i) = (s a).val i := by
  intro V c res M A W O hw hc s hcompat
  have comp {D E F : R.Opens} (h : D ≤ E) (k : E ≤ F) (x : Γ(R, F)) :
      res h (res k x) = res (h.trans k) x := by
    change (R.presheaf.map (homOfLE k).op ≫ R.presheaf.map (homOfLE h).op).hom x = _
    rw [← Functor.map_comp]
    rfl
  have cover (i : I) : W ⊓ V i ≤ ⨆ a, O a ⊓ V i := by
    intro x hx
    obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp (hc hx.1)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨a, ha, hx.2⟩
  have glue (i : I) : ∃! t : Γ(R, W ⊓ V i), ∀ a,
      res (inf_le_inf_right (V i) (hw a)) t = (s a).val i :=
    R.sheaf.existsUnique_gluing' (fun a => O a ⊓ V i) (W ⊓ V i)
      (fun a => homOfLE (inf_le_inf_right (V i) (hw a))) (cover i)
      (fun a => (s a).val i) (hcompat i)
  choose t ht using fun i => (glue i).exists
  have transition (i j : I) :
      res (show W ⊓ V i ⊓ V j ≤ W ⊓ V i from inf_le_left) (t i) =
        res (inf_le_left.trans inf_le_right : W ⊓ V i ⊓ V j ≤ V i) (c i j) *
        res (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
          W ⊓ V i ⊓ V j ≤ W ⊓ V j) (t j) := by
    apply R.sheaf.section_ext (W ⊓ V i ⊓ V j)
    intro x hx
    obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp (hc hx.1.1)
    have h : O a ⊓ V i ⊓ V j ≤ W ⊓ V i ⊓ V j :=
      inf_le_inf_right (V j) (inf_le_inf_right (V i) (hw a))
    have hxD : x ∈ O a ⊓ V i ⊓ V j := ⟨⟨ha, hx.1.2⟩, hx.2⟩
    have localEq :
        res h (res (show W ⊓ V i ⊓ V j ≤ W ⊓ V i from inf_le_left) (t i)) =
          res h (res (inf_le_left.trans inf_le_right : W ⊓ V i ⊓ V j ≤ V i) (c i j) *
            res (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
              W ⊓ V i ⊓ V j ≤ W ⊓ V j) (t j)) := by
      have he := (s a).property i j
      rw [← ht i a, ← ht j a] at he
      simp only [map_mul, comp] at he ⊢
      exact he
    rw [← R.presheaf.germ_res_apply (homOfLE h) x hxD,
        ← R.presheaf.germ_res_apply (homOfLE h) x hxD]
    exact congrArg (fun y : Γ(R, O a ⊓ V i ⊓ V j) =>
      R.presheaf.germ (O a ⊓ V i ⊓ V j) x hxD y) localEq
  refine ⟨⟨t, transition⟩, fun a i => ht i a, ?_⟩
  intro y hy
  apply Subtype.ext
  funext i
  exact (glue i).unique (fun a => hy a i) (ht i)
