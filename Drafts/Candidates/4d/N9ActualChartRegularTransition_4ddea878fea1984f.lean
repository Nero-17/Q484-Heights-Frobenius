import N9ActualProductMilneTerminal
import N9FiniteChartPreimage
import N9CartierGermRegular
import N9VeroneseStalkTransition

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Projection.ProjectiveChart
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192
theorem Q484.Local.n9ActualChartRegularTransition :
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Projection.ProjectiveChart in
∀ {I K L : Type} [Field K] [Field L] (A : AbelianVariety K)
    (s : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)) (k N : ℕ)
    (hM : A.MilneFiniteFlat) (hN : 0 < N),
    let B := n9FWActualAbelian A s k
    ∀ {R : Scheme.{0}} [AlgebraicGeometry.IsIntegral R]
      (j : R ⟶ B.variety.left) [IsClosedImmersion j]
      (e : B.variety.left ⟶ space I L) [IsClosedImmersion e]
      (fs : List ↥(grading I L 1)) (r : Fin fs.length) (i : I),
    letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
    let G := j ≫ (B.multiplication (N : ℤ)).left ≫ e
    let O := (TopologicalSpace.Opens.map G.base).obj (U L i)
    (IsAffineOpen O →
      (G.app (U L i)).hom (chartEquiv L i (specialize L i (fs.get r).val)) ≠ 0) →
    AlgebraicGeometry.IsFinite G ∧ IsAffineOpen O ∧
    ∀ (η : R) (u : I) (hi : η ∈ O) (hu : η ∈ G ⁻¹ᵁ U L u),
    let S := ↥(R.presheaf.stalk η)
    let g := fun (r : I) (hr : η ∈ G ⁻¹ᵁ U L r) (s : Γ(space I L, U L r)) =>
      (R.presheaf.germ (G ⁻¹ᵁ U L r) η hr).hom ((G.app (U L r)).hom s)
    let a : S := g i hi (chartEquiv L i (specialize L i (fs.get r).val))
    let b : S := g u hu (chartEquiv L u (specialize L u (fs.get r).val))
    a ≠ 0 ∧ Function.Injective (fun z : S => z * a) ∧
    b ≠ 0 ∧ Function.Injective (fun z : S => z * b) ∧
    (∃! v : Sˣ, b = (v : S) * a) ∧
    ∃ v : Sˣ, (v : S) = g u hu (sectionEquiv L u (ratio L u i)) ∧
      (↑(v⁻¹) : S) = g i hi (sectionEquiv L i (ratio L i u)) ∧
      b = (v : S) * a ∧
      Ideal.span ({b} : Set S) = Ideal.span ({a} : Set S) ∧
      Module.length S (S ⧸ Ideal.span ({a} : Set S)) =
        Module.length S (S ⧸ Ideal.span ({b} : Set S)) := by
  intro I K L instK instL A s k N hM hN B R hR j hj e he fs r i G O hsec
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  haveI hμ : AlgebraicGeometry.IsFinite (B.multiplication (N : ℤ)).left :=
    (n9ActualProductMilneTerminal A s k N hM hN).2.2
  have hc : ∀ z : space I L, ∃ t : I, z ∈ U L t := by
    intro z
    apply TopologicalSpace.Opens.mem_iSup.mp
    rw [cover I L]
    trivial
  haveI hG : AlgebraicGeometry.IsFinite G :=
    (n9FiniteChartPreimage j (B.multiplication (N : ℤ)).left e (U L) (affine_U L) hc).1
  have hO : IsAffineOpen O := (affine_U L i).preimage G
  refine ⟨hG, hO, ?_⟩
  intro η u hi hu S g a b
  have reg := n9CartierGermRegular (X := R) (U := O) _ (hsec hO) η hi
  have trans := n9VeroneseStalkTransition G η i u hi hu fs r
  obtain ⟨v, hv, hvInv, hvb, hspan, hlen⟩ := trans
  have hb : b ≠ 0 := by
    change b = (v : S) * a at hvb
    rw [hvb]
    exact mul_ne_zero v.ne_zero reg.1
  refine ⟨reg.1, reg.2.1, hb, ?_, (reg.2.2 b).mp hspan, v, hv, hvInv, hvb, hspan, hlen⟩
  intro x y hxy
  exact mul_right_cancel₀ hb hxy
