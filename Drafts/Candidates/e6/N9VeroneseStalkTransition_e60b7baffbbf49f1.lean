import Q484.Projection.VeroneseTransition
import N9StalkChartPull
import N9OverlapRatioLength

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
open Q484.Projection.Veronese
set_option backward.isDefEq.respectTransparency false in
theorem Q484.Local.n9VeroneseStalkTransition :
open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart in
∀ {I L : Type} [Field L] {R : Scheme.{0}} (G : R ⟶ space I L)
    (η : R) (i j : I) (hi : η ∈ G ⁻¹ᵁ U L i) (hj : η ∈ G ⁻¹ᵁ U L j)
    (fs : List (grading I L 1)) (k : Fin fs.length),
    letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
    let S := ↥(R.presheaf.stalk η)
    let g := fun (r : I) (hr : η ∈ G ⁻¹ᵁ U L r) (s : Γ(space I L, U L r)) =>
      (R.presheaf.germ (G ⁻¹ᵁ U L r) η hr).hom ((G.app (U L r)).hom s)
    let a : S := g i hi (chartEquiv L i (specialize L i (fs.get k).val))
    let b : S := g j hj (chartEquiv L j (specialize L j (fs.get k).val))
    ∃ v : Sˣ, (v : S) = g j hj (sectionEquiv L j (ratio L j i)) ∧
      (↑(v⁻¹) : S) = g i hi (sectionEquiv L i (ratio L i j)) ∧
      b = (v : S) * a ∧
      Ideal.span ({b} : Set S) = Ideal.span ({a} : Set S) ∧
      Module.length S (S ⧸ Ideal.span ({a} : Set S)) =
        Module.length S (S ⧸ Ideal.span ({b} : Set S)) := by
  intro I L inst R G η i j hi hj fs k
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  let u := R.fromSpecStalk η ≫ G
  obtain ⟨ti, ei⟩ := Q484.Local.n9StalkChartPull G η (U L i) hi
  obtain ⟨tj, ej⟩ := Q484.Local.n9StalkChartPull G η (U L j) hj
  let ρ := (Scheme.ΓSpecIso (R.presheaf.stalk η)).hom.hom
  let S := ↥(R.presheaf.stalk η)
  let p := (fs.get k).val
  have hp : p.IsHomogeneous 1 := (fs.get k).property
  let r : S := ρ (coord u j tj i)
  let t : S := ρ (coord u i ti j)
  have hrt : r * t = 1 := by
    unfold r t
    rw [← map_mul, coord_transition, coord_self, map_one]
  let v : Sˣ := ⟨r, t, hrt, (mul_comm t r).trans hrt⟩
  let a : S := ρ (homValue u i ti p)
  let b : S := ρ (homValue u j tj p)
  have hb : b = (v : S) * a := by
    change ρ (homValue u j tj p) = ρ (coord u j tj i) * ρ (homValue u i ti p)
    rw [homValue_transition u j i tj ti hp, pow_one, map_mul]
  have he := Q484.Local.n9OverlapRatioLength (X := R) η v 1 a b
    (by rw [hb, Units.val_one, one_mul])
  have ha : a = (R.presheaf.germ (G ⁻¹ᵁ U L i) η hi).hom
      ((G.app (U L i)).hom (chartEquiv L i (specialize L i p))) :=
    ei (chartEquiv L i (specialize L i p))
  have hb2 : b = (R.presheaf.germ (G ⁻¹ᵁ U L j) η hj).hom
      ((G.app (U L j)).hom (chartEquiv L j (specialize L j p))) :=
    ej (chartEquiv L j (specialize L j p))
  refine ⟨v, ej (sectionEquiv L j (ratio L j i)), ei (sectionEquiv L i (ratio L i j)), ?_⟩
  have result := And.intro hb he.2
  rw [ha, hb2] at result
  exact result
