import Q484.Projection.VeroneseTransition

open CategoryTheory AlgebraicGeometry MvPolynomial Q484.Projection.ProjectiveChart
open scoped Classical
set_option backward.isDefEq.respectTransparency false in
theorem Q484.Local.n9ChartFamilyAdditive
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
    (∀ W : R.Opens, ∃ z : M W, ∀ i, z.val i = 0) ∧
    (∀ (W : R.Opens) (s t : M W), ∃ v : M W, ∀ i, v.val i = s.val i + t.val i) ∧
    (∀ (W : R.Opens) (s : M W) (r : Γ(R, W)), ∃ v : M W, ∀ i,
      v.val i = res (inf_le_left : W ⊓ V i ≤ W) r * s.val i) ∧
    (∀ {W U : R.Opens} (h : U ≤ W) (s t : M W) (i : I),
      res (inf_le_inf_right (V i) h) (s.val i + t.val i) =
      res (inf_le_inf_right (V i) h) (s.val i) + res (inf_le_inf_right (V i) h) (t.val i)) := by
  intro V c res M
  have comp {A B C : R.Opens} (h : A ≤ B) (k : B ≤ C) (x : Γ(R, C)) :
      res h (res k x) = res (h.trans k) x := by
    change (R.presheaf.map (homOfLE k).op ≫ R.presheaf.map (homOfLE h).op).hom x = _
    rw [← Functor.map_comp]
    rfl
  refine ⟨?_, ?_, ?_, fun _ _ _ _ _ _ => map_add _ _ _⟩
  · intro W
    refine ⟨⟨fun _ => 0, ?_⟩, fun _ => rfl⟩
    intro i j
    rw [map_zero, map_zero, mul_zero]
  · intro W s t
    refine ⟨⟨fun i => s.val i + t.val i, ?_⟩, fun _ => rfl⟩
    intro i j
    rw [map_add, map_add, mul_add, s.property i j, t.property i j]
  · intro W s r
    refine ⟨⟨fun i => res (inf_le_left : W ⊓ V i ≤ W) r * s.val i, ?_⟩, fun _ => rfl⟩
    intro i j
    rw [map_mul, map_mul, comp, comp, s.property i j, mul_left_comm]
