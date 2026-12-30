import N9CompatibleChartFrame
open CategoryTheory AlgebraicGeometry MvPolynomial Q484.Projection.ProjectiveChart
open scoped Classical
set_option backward.isDefEq.respectTransparency false in
theorem Q484.Local.n9ChartFamilyLocalCoordinate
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

    ∀ (W : R.Opens) (i : I), W ≤ V i → ∀ r : Γ(R,W),
      ∃! s : M W, s.val i = res (inf_le_left : W ⊓ V i ≤ W) r := by
  intro V c res M W i hi r
  have comp {A B C : R.Opens} (h : A ≤ B) (k : B ≤ C) (x : Γ(R,C)) :
      res h (res k x) = res (h.trans k) x := by
    change (R.presheaf.map (homOfLE k).op ≫ R.presheaf.map (homOfLE h).op).hom x = _
    rw [← CategoryTheory.Functor.map_comp]
    rfl
  let a : ∀ j : I, Γ(R,W ⊓ V j) := fun j =>
    res inf_le_right (c j i) * res inf_le_left r
  have ha : ∀ j k : I, res (show W ⊓ V j ⊓ V k ≤ W ⊓ V j from inf_le_left) (a j) =
      res (inf_le_left.trans inf_le_right : W ⊓ V j ⊓ V k ≤ V j) (c j k) *
      res (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
        W ⊓ V j ⊓ V k ≤ W ⊓ V k) (a k) := by
    intro j k
    let Ujk := W ⊓ V j ⊓ V k
    have hj : Ujk ≤ V j := inf_le_left.trans inf_le_right
    have hk : Ujk ≤ V k := inf_le_right
    have hc : res hj (c j k) * res hk (c k i) = res hj (c j i) := by
      unfold res c
      rw [(n9ActualChartCoordinateFrame G j Ujk hj).1 k,
        (n9ActualChartCoordinateFrame G k Ujk hk).1 i,
        (n9ActualChartCoordinateFrame G j Ujk hj).1 i]
      exact n9PulledChartCocycle G j k i Ujk hj hk
    simp only [a, map_mul, comp, ← mul_assoc]
    exact congrArg (fun y => y * res (inf_le_left.trans inf_le_left : Ujk ≤ W) r) hc.symm
  refine ⟨⟨a, ha⟩, ?_, ?_⟩
  · change res (inf_le_right : W ⊓ V i ≤ V i) (c i i) * res inf_le_left r = _
    rw [show res (inf_le_right : W ⊓ V i ≤ V i) (c i i) = 1 from
      (n9ActualChartCoordinateFrame G i (W ⊓ V i) inf_le_right).2.1, one_mul]
  · intro t ht
    apply Subtype.ext
    funext j
    have h := t.property j i
    rw [ht] at h
    have u : W ⊓ V j ≤ W ⊓ V j ⊓ V i := le_inf le_rfl (inf_le_left.trans hi)
    have hh := congrArg (res u) h
    simp only [map_mul, comp] at hh
    have hid (x : Γ(R,W ⊓ V j)) : res le_rfl x = x := by
      change (R.presheaf.map (𝟙 (Opposite.op (W ⊓ V j)))).hom x = x
      rw [CategoryTheory.Functor.map_id]
      rfl
    exact (hid (t.val j)).symm.trans hh
