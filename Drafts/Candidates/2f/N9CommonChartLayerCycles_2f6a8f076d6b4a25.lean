import Mathlib
import N9CommonChartParentCycles
import N9CartierCycleRegroup
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Projection.ProjectiveChart Function.locallyFinsuppWithin
open scoped Classical ENat
set_option maxHeartbeats 1800000 in
theorem Q484.Local.n9CommonChartLayerCycles :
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
        (η₀ : B.variety.left)
        (hnext : ∀ n, P (n+1) = (P n).biUnion (C n))
        (havoid : ∀ r : Fin fs.length, ∀ p ∈ P r.val,
          ¬ closure ({p} : Set B.variety.left) ⊆ cut (fs.get r))
        (hmem : ∀ r : Fin fs.length, ∀ p ∈ P r.val,
          let T := closure ({p} : Set B.variety.left) ∩ cut (fs.get r)
          ∀ q : B.variety.left, q ∈ C r.val p ↔ ∃ D ∈ irreducibleComponents ↥T,
            closure ({q} : Set B.variety.left) = (Subtype.val : ↥T → B.variety.left) '' D)
        (hweights : ∀ l : ℕ → B.variety.left → B.variety.left → ℕ,
          (∀ n < fs.length, ∀ p ∈ P n, ∀ q, q ∈ C n p ↔ 0 < l n p q) →
          ∃ m : ℕ → B.variety.left → ℕ,
            m 0 η₀ = 1 ∧
            (∀ n ≤ fs.length, ∀ q, q ∈ P n ↔ 0 < m n q) ∧
            (∀ n < fs.length, ∀ q, m (n+1) q = ∑ p ∈ P n, m n p * l n p q)),
        ∃ (i : B.variety.left → I), (∀ q, F q ∈ U L (i q)) ∧
          ∃ l : ℕ → B.variety.left → B.variety.left → ℕ,
            (∀ n < fs.length, ∀ p ∈ P n, ∀ q, q ∈ C n p ↔ 0 < l n p q) ∧
            let D := fun (n : ℕ) (p : B.variety.left) =>
              (∑ q : ↥(C n p), Function.locallyFinsuppWithin.single q.val (l n p q.val) :
                AlgebraicCycle B.variety.left ℕ)
            (∀ r : Fin fs.length, ∀ p ∈ P r.val,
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
                        (Ring.ord ↥(R.presheaf.stalk (x q)) (g (fs.get r) q)).toNat)) ∧
            ∃ m : ℕ → B.variety.left → ℕ,
              m 0 η₀ = 1 ∧
              (∀ n ≤ fs.length, ∀ q, q ∈ P n ↔ 0 < m n q) ∧
              (∀ n < fs.length, ∀ q, m (n+1) q = ∑ p ∈ P n, m n p * l n p q) ∧
              ∀ n < fs.length,
                let Z : AlgebraicCycle B.variety.left ℕ := ∑ p ∈ P n, m n p • D n p
                (∀ q : B.variety.left, Z q = m (n+1) q) ∧
                Z = ∑ q ∈ P (n+1), Function.locallyFinsuppWithin.single q (m (n+1) q) := by
  intro I K L _ _ A s k N hM hN B hft hcompact e he fs F cut P C eta0 hnext havoid hmem hweights
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  obtain ⟨i, hi, l, hlocal, hparents⟩ :=
    n9CommonChartParentCycles A s k N hM hN e fs P C hnext havoid hmem
  obtain ⟨m, hm0, hm, hrec⟩ := hweights l hlocal
  refine ⟨i, hi, l, hlocal, ?_⟩
  intro D
  refine ⟨hparents, m, hm0, hm, hrec, ?_⟩
  intro n hn Z
  have hchildren : ∀ j < fs.length, ∀ q, q ∈ P (j+1) ↔ ∃ p ∈ P j, q ∈ C j p := by
    intro j _ q
    rw [hnext j, Finset.mem_biUnion]
  have grouped := n9CartierCycleRegroup B.variety.left fs P C m l hchildren hlocal hrec n hn
  have eqZ : Z = ∑ p ∈ P n, ∑ q ∈ C n p,
      (single q (m n p * l n p q) : AlgebraicCycle B.variety.left ℕ) := by
    unfold Z
    refine Finset.sum_congr rfl ?_
    intro p _
    unfold D
    rw [Finset.smul_sum]
    rw [← Finset.sum_attach (C n p) (fun q => (single q (m n p * l n p q) : AlgebraicCycle B.variety.left ℕ))]
    refine Finset.sum_congr rfl ?_
    intro q _
    apply Function.locallyFinsuppWithin.ext
    intro y
    simp only [coe_nsmul, Pi.smul_apply, single_apply, smul_eq_mul]
    split <;> simp
  rw [eqZ]
  exact grouped
