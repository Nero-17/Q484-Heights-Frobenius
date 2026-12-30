import Mathlib
import N9ReducedParentImage
import N9ActualChartSectionNonzero
import N9ActualChartRegularTransition
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Projection.ProjectiveChart
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
theorem Q484.Local.n9FixedParentAllChildGerms :
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Projection.ProjectiveChart in
open scoped Classical in
∀ {I K L : Type} [Field K] [Field L] (A : AbelianVariety K)
    (s : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)) (k N : ℕ)
    (hM : A.MilneFiniteFlat) (hN : 0 < N),
    let B := n9FWActualAbelian A s k
    ∀ [LocallyOfFiniteType B.variety.hom]
      (e : B.variety.left ⟶ space I L) [IsClosedImmersion e]
      (fs : List ↥(grading I L 1)) (r : Fin fs.length),
      letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
      let F := (B.multiplication (N : ℤ)).left ≫ e
      let cut := F ⁻¹' (↑(Proj.basicOpen (grading I L) (fs.get r).val) : Set (space I L))ᶜ
      ∀ (Q : Finset B.variety.left) (i : ↥Q → I) (hi : ∀ q : ↥Q, F q.val ∈ U L (i q))
        (Y : Set B.variety.left) (hY : IsClosed Y) (hirr : IsIrreducible Y) (havoid : ¬ Y ⊆ cut),
        ∃ (R : Scheme.{0}) (j : R ⟶ B.variety.left),
          AlgebraicGeometry.IsIntegral R ∧ IsClosedImmersion j ∧ Set.range j = Y ∧
          ∀ (C : Finset B.variety.left) (hC : ∀ q, q ∈ C ↔ q ∈ Q ∧ q ∈ Y),
            let G := j ≫ F
            let u := fun q : ↥C => i ⟨q.val, ((hC q.val).mp q.property).1⟩
            ∃ (x : ↥C → R) (hx : ∀ q : ↥C, x q ∈ G ⁻¹ᵁ U L (u q)),
              let g := fun (f : ↥(grading I L 1)) (q : ↥C) =>
                (R.presheaf.germ (G ⁻¹ᵁ U L (u q)) (x q) (hx q)).hom
                  ((G.app (U L (u q))).hom (chartEquiv L (u q) (specialize L (u q) f.val)))
              (∀ q : ↥C, j (x q) = q.val) ∧
              (∀ q : ↥C, Function.Injective
                (fun z : ↥(R.presheaf.stalk (x q)) => z * g (fs.get r) q)) ∧
              ∃ l : B.variety.left → ℕ,
                (∀ q : ↥C, l q.val =
                  (Ring.ord ↥(R.presheaf.stalk (x q)) (g (fs.get r) q)).toNat) ∧
                (∀ q, q ∉ C → l q = 0) := by
  intro I K L _ _ A s k N hM hN B hft e he fs r F cut Q i hi Y hY hirr havoid
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  let f := B.variety.left.fromSpecResidueField hirr.genericPoint
  obtain ⟨_, hint, hj, hr, _⟩ := n9ReducedParentImage L B.variety.left B.variety.hom Y hY hirr
  let j := f.imageι
  haveI : AlgebraicGeometry.IsIntegral f.image := hint
  haveI : IsClosedImmersion j := hj
  have hrange : Set.range j = Y := hr
  refine ⟨f.image, j, hint, hj, hrange, ?_⟩
  intro C hC G u
  have hlift : ∀ q : ↥C, ∃ x : f.image, j x = q.val := by
    intro q
    change q.val ∈ Set.range j
    rw [hrange]
    exact ((hC q.val).mp q.property).2
  choose x hjx using hlift
  have hx : ∀ q : ↥C, x q ∈ G ⁻¹ᵁ U L (u q) := by
    intro q
    change F (j (x q)) ∈ U L (u q)
    rw [hjx q]
    exact hi ⟨q.val, ((hC q.val).mp q.property).1⟩
  refine ⟨x, hx, ?_⟩
  intro g
  refine ⟨hjx, ?_, ?_⟩
  · intro q
    have hsec : IsAffineOpen (G ⁻¹ᵁ U L (u q)) →
        (G.app (U L (u q))).hom (chartEquiv L (u q) (specialize L (u q) (fs.get r).val)) ≠ 0 := by
      intro ha
      apply n9ActualChartSectionNonzero j (B.multiplication (N : ℤ)).left e fs r (u q) ha ⟨x q, hx q⟩
      rw [hrange]
      exact havoid
    have ht := n9ActualChartRegularTransition A s k N hM hN j e fs r (u q) hsec
    exact (ht.2.2 (x q) (u q) (hx q) (hx q)).2.1
  · refine ⟨fun y => if hy : y ∈ C then
        (Ring.ord ↥(f.image.presheaf.stalk (x ⟨y,hy⟩)) (g (fs.get r) ⟨y,hy⟩)).toNat
      else 0, ?_, ?_⟩
    · intro q
      simp only [dif_pos q.property]
    · intro q hq
      simp only [dif_neg hq]
