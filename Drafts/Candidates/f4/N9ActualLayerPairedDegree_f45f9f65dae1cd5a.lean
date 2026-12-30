import Mathlib
import N9CommonChartLayerCycles
import N9ParentUnitPairedTransfer
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Projection.ProjectiveChart
open scoped Classical ENat
set_option maxHeartbeats 2400000 in
theorem Q484.Local.n9ActualLayerPairedDegree :
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Projection.ProjectiveChart in
open scoped Classical ENat in
∀ {I K L : Type} [Field K] [Field L] [IsAlgClosed L] (A : AbelianVariety K)
    (s : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)) (k N : ℕ)
    (hM : A.MilneFiniteFlat) (hN : 0 < N),
    let B := n9FWActualAbelian A s k
    ∀ [LocallyOfFiniteType B.variety.hom] [CompactSpace B.variety.left] [IsSeparated B.variety.hom]
      (pairing : AlgebraicCycle B.variety.left ℕ →+ ℤ)
          (hn : ∀ p : B.variety.left, 0 ≤ pairing (Function.locallyFinsuppWithin.single p 1))
          (hzero : ∀ p : B.variety.left, IsClosed ({p} : Set B.variety.left) →
            pairing (Function.locallyFinsuppWithin.single p 1) = Int.ofNat
              (AlgebraicCycle.degree B.variety.hom (Function.locallyFinsuppWithin.single p 1) : ℕ)),
          ∃ d : B.variety.left → ℕ,
            (∀ p, pairing (Function.locallyFinsuppWithin.single p 1) = (d p : ℤ)) ∧
          ∀ (e : B.variety.left ⟶ space I L) [IsClosedImmersion e]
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
            (hc : ∀ q ∈ P fs.length, IsClosed ({q} : Set B.variety.left))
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
                  (∀ n < fs.length,
                    let Z : AlgebraicCycle B.variety.left ℕ := ∑ p ∈ P n, m n p • D n p
                    (∀ q : B.variety.left, Z q = m (n+1) q) ∧
                    Z = ∑ q ∈ P (n+1), Function.locallyFinsuppWithin.single q (m (n+1) q)) ∧
                  ∀ (G : B.variety.left → Type) [∀ p, AddCommGroup (G p)]
                    (cls : ∀ p, (B.variety ⟶ B.variety) → G p) (deg : ∀ p, G p →+ ℤ)
                    (hunit : ∀ i < fs.length, ∀ p ∈ P i, deg p (cls p (𝟙 B.variety)) =
                      pairing (Function.locallyFinsuppWithin.single p 1)),
                    let c := fun (p : B.variety.left) (t : ℤ) => cls p (B.multiplication t)
                    (∀ i < fs.length, ∀ p ∈ P i, ∀ x y z : ℤ, c p (x+y+z) + c p x + c p y + c p z =
                      c p (x+y) + c p (x+z) + c p (y+z)) →
                    (∀ i < fs.length, ∀ p ∈ P i, c p (-1) = c p 1) →
                    (∀ n < fs.length, ∀ p ∈ P n, pairing (D n p) = deg p (c p (N : ℤ))) →
                    (∀ i < fs.length, ∀ p ∈ P i, (∑ q ∈ P (i+1), l i p q * d q) = N^2 * d p) ∧
                    (∑ q ∈ P fs.length, m fs.length q * d q) =
                      (∑ p ∈ P 0, m 0 p * d p) * N^(2*fs.length) ∧
                    ∀ i < fs.length,
                      let Z : AlgebraicCycle B.variety.left ℕ := ∑ p ∈ P i, m i p • D i p
                      (∀ q : B.variety.left, Z q = m (i+1) q) ∧
                      Z = (∑ q ∈ P (i+1), Function.locallyFinsuppWithin.single q (m (i+1) q)) ∧
                      pairing Z = ((N^2 * (∑ p ∈ P i, m i p * d p) : ℕ) : ℤ) := by
  intro I K L _ _ _ A s k N hM hN B hft hcompact hsep pairing hn hzero
  obtain ⟨d, hd, transfer⟩ := n9ParentUnitPairedTransfer B pairing hn hzero
  refine ⟨d, hd, ?_⟩
  intro e he fs F cut P C eta0 hnext havoid hmem hc hweights
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  obtain ⟨i, hi, l, hlocal, hparents, m, hm0, hm, hrec, hlayers⟩ :=
    n9CommonChartLayerCycles A s k N hM hN e fs P C eta0 hnext havoid hmem hweights
  refine ⟨i, hi, l, hlocal, ?_⟩
  intro D
  refine ⟨hparents, m, hm0, hm, hrec, hlayers, ?_⟩
  intro G inst cls deg hunit c hcube hsymm hcal
  have hchildren : ∀ n < fs.length, ∀ q, q ∈ P (n+1) ↔ ∃ p ∈ P n, q ∈ C n p := by
    intro n _ q
    rw [hnext n, Finset.mem_biUnion]
  have hoff : ∀ n < fs.length, ∀ q, q ∉ P (n+1) → m (n+1) q = 0 := by
    intro n h q hq
    exact Nat.eq_zero_of_not_pos (mt (hm (n+1) h q).mpr hq)
  refine transfer fs P C m l N hN G cls deg hunit hcube hsymm D
    hchildren hlocal (fun n h q _ => hrec n h q) hoff hc ?_
  intro n h p hp
  obtain ⟨R, j, _, _, _, x, hx, hjx, hinj, hl, hD⟩ := hparents ⟨n, h⟩ p hp
  let g := fun (f : ↥(grading I L 1)) (q : ↥(C n p)) =>
    (R.presheaf.germ ((j ≫ F) ⁻¹ᵁ U L (i q.val)) (x q) (hx q)).hom
      (((j ≫ F).app (U L (i q.val))).hom (chartEquiv L (i q.val) (specialize L (i q.val) f.val)))
  exact ⟨R, (fun y => j y), x, g, hjx, hinj, hl, hD, hcal n h p hp⟩
