import Q484.Projection.VeroneseTransition

open CategoryTheory AlgebraicGeometry MvPolynomial Q484.Projection.ProjectiveChart
open scoped Classical
set_option backward.isDefEq.respectTransparency false in
theorem Q484.Local.n9ChartFamilyRestrictions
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
    ∃ restrict : ∀ {W U : R.Opens}, U ≤ W → M W → M U,
      (∀ {W U : R.Opens} (h : U ≤ W) (s : M W) (i : I),
        (restrict h s).val i = res (inf_le_inf_right (V i) h) (s.val i)) ∧
      (∀ (W : R.Opens) (s : M W), restrict le_rfl s = s) ∧
      (∀ {W U T : R.Opens} (h : U ≤ W) (k : T ≤ U) (s : M W),
        restrict k (restrict h s) = restrict (k.trans h) s) ∧
      (∀ {W U : R.Opens} (h : U ≤ W) (s : M W) (r : Γ(R, W)) (i : I),
        res (inf_le_inf_right (V i) h)
          (res (inf_le_left : W ⊓ V i ≤ W) r * s.val i) =
          res (inf_le_left : U ⊓ V i ≤ U) (res h r) * (restrict h s).val i) := by
  intro V c res M
  have comp {A B C : R.Opens} (h : A ≤ B) (k : B ≤ C) (x : Γ(R, C)) :
      res h (res k x) = res (h.trans k) x := by
    change (R.presheaf.map (homOfLE k).op ≫ R.presheaf.map (homOfLE h).op).hom x = _
    rw [← Functor.map_comp]
    rfl
  let restrict : ∀ {W U : R.Opens}, U ≤ W → M W → M U :=
    fun {W U} h s => ⟨fun i => res (inf_le_inf_right (V i) h) (s.val i), by
      intro i j
      have e := congrArg (res (inf_le_inf_right (V j) (inf_le_inf_right (V i) h)))
        (s.property i j)
      simp only [map_mul, comp] at e ⊢
      exact e⟩
  refine ⟨@restrict, fun _ _ _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro W s
    apply Subtype.ext
    funext i
    change (R.presheaf.map (𝟙 (Opposite.op (W ⊓ V i)))).hom (s.val i) = s.val i
    rw [CategoryTheory.Functor.map_id]
    rfl
  · intro W U T h k s
    apply Subtype.ext
    funext i
    exact comp (inf_le_inf_right (V i) k) (inf_le_inf_right (V i) h) (s.val i)
  · intro W U h s r i
    rw [map_mul, comp, comp]
    rfl
