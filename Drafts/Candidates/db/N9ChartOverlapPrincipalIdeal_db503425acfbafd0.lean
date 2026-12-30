import N9VeroneseStalkTransition

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
theorem Q484.Local.n9ChartOverlapPrincipalIdeal
    {I L : Type} [Field L] {R : Scheme.{0}} (G : R ⟶ space I L)
    (i j : I) (fs : List (grading I L 1)) (k : Fin fs.length)
    (W : R.Opens) (hi : W ≤ G ⁻¹ᵁ U L i) (hj : W ≤ G ⁻¹ᵁ U L j) :
    letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
    let res := fun (t : I) (h : W ≤ G ⁻¹ᵁ U L t) (s : Γ(space I L, U L t)) =>
      (R.presheaf.map (homOfLE h).op).hom ((G.app (U L t)).hom s)
    let a := res i hi (chartEquiv L i (specialize L i (fs.get k).val))
    let b := res j hj (chartEquiv L j (specialize L j (fs.get k).val))
    ∃ v : (↥(R.presheaf.obj (Opposite.op W)))ˣ,
      (v : ↥(R.presheaf.obj (Opposite.op W))) = res j hj (sectionEquiv L j (ratio L j i)) ∧
      (↑(v⁻¹) : ↥(R.presheaf.obj (Opposite.op W))) = res i hi (sectionEquiv L i (ratio L i j)) ∧
      b = (v : ↥(R.presheaf.obj (Opposite.op W))) * a ∧
      Ideal.span ({b} : Set ↥(R.presheaf.obj (Opposite.op W))) =
        Ideal.span ({a} : Set ↥(R.presheaf.obj (Opposite.op W))) := by
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  intro res a b
  let u := res j hj (sectionEquiv L j (ratio L j i))
  let t := res i hi (sectionEquiv L i (ratio L i j))
  have hg (x : R) (hx : x ∈ W) (r : I) (h : W ≤ G ⁻¹ᵁ U L r)
      (s : Γ(space I L, U L r)) :
      (R.presheaf.germ W x hx).hom (res r h s) =
        (R.presheaf.germ (G ⁻¹ᵁ U L r) x (h hx)).hom ((G.app (U L r)).hom s) :=
    R.presheaf.germ_res_apply (homOfLE h) x hx ((G.app (U L r)).hom s)
  have hut : u * t = 1 := by
    apply TopCat.Presheaf.section_ext R.sheaf W
    intro x hx
    obtain ⟨v, hv, ht, _⟩ := n9VeroneseStalkTransition G x i j (hi hx) (hj hx) fs k
    change (R.presheaf.germ W x hx).hom (u * t) = (R.presheaf.germ W x hx).hom 1
    unfold u t
    rw [map_mul, map_one, hg, hg, ← hv, ← ht]
    simp
  let v : (↥(R.presheaf.obj (Opposite.op W)))ˣ :=
    ⟨u, t, hut, (mul_comm t u).trans hut⟩
  have hb : b = (v : ↥(R.presheaf.obj (Opposite.op W))) * a := by
    change b = u * a
    apply TopCat.Presheaf.section_ext R.sheaf W
    intro x hx
    obtain ⟨w, hw, _, he, _⟩ := n9VeroneseStalkTransition G x i j (hi hx) (hj hx) fs k
    change (R.presheaf.germ W x hx).hom b = (R.presheaf.germ W x hx).hom (u * a)
    unfold b u a
    rw [map_mul, hg, hg, hg, ← hw]
    exact he
  refine ⟨v, rfl, rfl, hb, ?_⟩
  rw [hb]
  exact Ideal.span_singleton_mul_left_unit v.isUnit a
