import Mathlib
import N9CommonChartParentLengths
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Projection.ProjectiveChart
open scoped Classical ENat
theorem Q484.Local.n9CommonChartParentCycles :
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Projection.ProjectiveChart in
open scoped Classical ENat in
∀ {I K L : Type} [Field K] [Field L] (A : AbelianVariety K)
    (s : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)) (k N : ℕ)
    (hM : A.MilneFiniteFlat) (hN : 0 < N),
    let B := n9FWActualAbelian A s k
    ∀ [LocallyOfFiniteType B.variety.hom] [CompactSpace B.variety.left]
      (e : B.variety.left ⟶ space I L) [IsClosedImmersion e]
      (fs : List ↥(grading I L 1)),
      letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
      let F := (B.multiplication (N : ℤ)).left ≫ e
      let cut := fun f : grading I L 1 =>
        F ⁻¹' (↑(Proj.basicOpen (grading I L) f.val) : Set (space I L))ᶜ
      ∀ (P : ℕ → Finset B.variety.left)
        (C : ℕ → B.variety.left → Finset B.variety.left)
        (hnext : ∀ n, P (n+1) = (P n).biUnion (C n))
        (havoid : ∀ r : Fin fs.length, ∀ p ∈ P r.val,
          ¬ closure ({p} : Set B.variety.left) ⊆ cut (fs.get r))
        (hmem : ∀ r : Fin fs.length, ∀ p ∈ P r.val,
          let T := closure ({p} : Set B.variety.left) ∩ cut (fs.get r)
          ∀ q : B.variety.left, q ∈ C r.val p ↔ ∃ D ∈ irreducibleComponents ↥T,
            closure ({q} : Set B.variety.left) = (Subtype.val : ↥T → B.variety.left) '' D),
        ∃ (i : B.variety.left → I), (∀ q, F q ∈ U L (i q)) ∧
          ∃ l : ℕ → B.variety.left → B.variety.left → ℕ,
            (∀ n < fs.length, ∀ p ∈ P n, ∀ q, q ∈ C n p ↔ 0 < l n p q) ∧
            let D := fun (n : ℕ) (p : B.variety.left) =>
              (∑ q : ↥(C n p), Function.locallyFinsuppWithin.single q.val (l n p q.val) :
                AlgebraicCycle B.variety.left ℕ)
            ∀ r : Fin fs.length, ∀ p ∈ P r.val,
              let Y := closure ({p} : Set B.variety.left)
              let children := C r.val p
              ∃ (R : Scheme.{0}) (j : R ⟶ B.variety.left),
                AlgebraicGeometry.IsIntegral R ∧ IsClosedImmersion j ∧ Set.range j = Y ∧
                  let G := j ≫ F
                  let u := fun q : ↥children => i q.val
                  ∃ (x : ↥children → R) (hx : ∀ q : ↥children, x q ∈ G ⁻¹ᵁ U L (u q)),
                    let g := fun (f : ↥(grading I L 1)) (q : ↥children) =>
                      (R.presheaf.germ (G ⁻¹ᵁ U L (u q)) (x q) (hx q)).hom
                        ((G.app (U L (u q))).hom (chartEquiv L (u q) (specialize L (u q) f.val)))
                    (∀ q : ↥children, j (x q) = q.val) ∧
                    (∀ q : ↥children, Function.Injective
                      (fun z : ↥(R.presheaf.stalk (x q)) => z * g (fs.get r) q)) ∧
                    let l := l r.val p;
                      (∀ q : ↥children, l q.val =
                        (Ring.ord ↥(R.presheaf.stalk (x q)) (g (fs.get r) q)).toNat) ∧
                      D r.val p = (∑ q : ↥children, Function.locallyFinsuppWithin.single (j (x q))
                        (Ring.ord ↥(R.presheaf.stalk (x q)) (g (fs.get r) q)).toNat) := by
  intro I K L _ _ A s k N hM hN B hft hcompact e he fs F cut P C hnext havoid hmem
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  obtain ⟨i, hi, l, hlocal, hparents⟩ :=
    n9CommonChartParentLengths A s k N hM hN e fs P C hnext havoid hmem
  refine ⟨i, hi, l, hlocal, ?_⟩
  intro D r p hp
  obtain ⟨R, j, hR, hj, hr, x, hx, hjx, hinj, hl, _⟩ := hparents r p hp
  refine ⟨R, j, hR, hj, hr, x, hx, hjx, hinj, hl, ?_⟩
  apply Finset.sum_congr rfl
  intro q _
  rw [hjx q, hl q]
