import N9ActualLayerIntrinsicCycle
import N9ClosedCompositeCycleEvaluation
import N9ClosedImmersionCyclePushforward
import N9ActualLayerZeroLength
import N9IntrinsicOriginalCycle
import N9ZeroSchemeChildLift
import N9ActualChartSubschemeStalk
import N9ZeroSchemeLengthPushforward
import N9ActualProductMilneTerminal
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Projection.ProjectiveChart
open scoped Classical ENat
set_option maxHeartbeats 2400000 in
theorem Q484.Local.n9ActualLayerCompositePush :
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
                    ∃ hj : IsClosedImmersion j,
                    letI := hj
                    AlgebraicGeometry.IsIntegral R ∧ Set.range j = Y ∧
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
                            (Ring.ord ↥(R.presheaf.stalk (x q)) (g (fs.get r) q)).toNat) ∧
                          letI : AlgebraicGeometry.IsFinite (B.multiplication (N : ℤ)).left :=
                            (n9ActualProductMilneTerminal A s k N hM hN).2.2
                          ∀ (J : R.IdealSheafData),
                            Set.range J.subschemeι = Set.preimage j (cut (fs.get r)) →
                            (∀ q : ↥children,
                              J.ideal ⟨G ⁻¹ᵁ U L (u q), (affine_U L (u q)).preimage G⟩ =
                                Ideal.span ({(G.app (U L (u q))).hom
                                  (chartEquiv L (u q) (specialize L (u q) (fs.get r).val))} :
                                    Set Γ(R, G ⁻¹ᵁ U L (u q)))) →
                            ∃ z : ↥children → J.subscheme, Function.Injective z ∧
                              (∀ q, J.subschemeι (z q) = x q) ∧
                              let len := fun q : ↥children =>
                                Module.length ↥(J.subscheme.presheaf.stalk (z q))
                                  ↥(J.subscheme.presheaf.stalk (z q))
                              (∀ q : ↥children, len q ≠ ⊤ ∧ (l q.val : ℕ∞) = len q ∧
                                (len q).toNat = l q.val) ∧
                              AlgebraicCycle.map j
                                (fun a : R => topologicalKrullDim ↥(closure ({a} : Set R)))
                                (fun b : B.variety.left => topologicalKrullDim ↥(closure ({b} : Set B.variety.left)))
                                (∑ q : ↥children, Function.locallyFinsuppWithin.single (x q)
                                  (len q).toNat : AlgebraicCycle R ℕ) = D r.val p ∧
                              let H := {w : J.subscheme // closure ({w} : Set J.subscheme) ∈
                                irreducibleComponents J.subscheme}
                              ∃ inst : Fintype H,
                                letI := inst
                                let fundamental : AlgebraicCycle J.subscheme ℕ :=
                                  ∑ w : H, Function.locallyFinsuppWithin.single w.val
                                    (Module.length ↥(J.subscheme.presheaf.stalk w.val)
                                      ↥(J.subscheme.presheaf.stalk w.val)).toNat
                                AlgebraicCycle.map (J.subschemeι ≫ j)
                                  (fun w : J.subscheme => topologicalKrullDim ↥(closure ({w} : Set J.subscheme)))
                                  (fun b : B.variety.left => topologicalKrullDim ↥(closure ({b} : Set B.variety.left)))
                                  fundamental = D r.val p ∧
                                let w := fun (X : Scheme.{0}) (y : X) =>
                                  topologicalKrullDim ↥(closure ({y} : Set X))
                                let onParent := AlgebraicCycle.map J.subschemeι
                                  (w J.subscheme) (w R) fundamental
                                onParent = (∑ q : ↥children, Function.locallyFinsuppWithin.single
                                  (x q) (len q).toNat : AlgebraicCycle R ℕ) ∧
                                AlgebraicCycle.map j (w R) (w B.variety.left) onParent =
                                  AlgebraicCycle.map (J.subschemeι ≫ j) (w J.subscheme)
                                    (w B.variety.left) fundamental ∧
                                AlgebraicCycle.map j (w R) (w B.variety.left) onParent = D r.val p) ∧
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
  obtain ⟨d, hd, h⟩ := n9ActualLayerIntrinsicCycle (I := I) A s k N hM hN pairing hn hzero
  refine ⟨d, hd, ?_⟩
  intro e he fs F cut P C eta0 hnext havoid hmem hc hweights
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  obtain ⟨i, hi, l, hlocal, hparents, htail⟩ :=
    h e fs P C eta0 hnext havoid hmem hc hweights
  refine ⟨i, hi, l, hlocal, ?_⟩
  intro D
  refine ⟨?_, htail⟩
  intro r p hp Y children
  obtain ⟨R, j, hj, hR, hrange, x, hx, hjx, hinj, hl, hD, hzeroLayer⟩ := hparents r p hp
  letI : IsClosedImmersion j := hj
  refine ⟨R, j, hj, ?_⟩
  dsimp only
  refine ⟨hR, hrange, x, hx, hjx, hinj, hl, hD, ?_⟩
  letI : AlgebraicGeometry.IsFinite (B.multiplication (N : ℤ)).left :=
    (n9ActualProductMilneTerminal A s k N hM hN).2.2
  intro J ht ha
  obtain ⟨z, hz, hzx, hlen, hpush, inst, hfund⟩ := hzeroLayer J ht ha
  refine ⟨z, hz, hzx, hlen, hpush, inst, ?_⟩
  let H := {w : J.subscheme // closure ({w} : Set J.subscheme) ∈
    irreducibleComponents J.subscheme}
  letI : Fintype H := inst
  let fundamental : AlgebraicCycle J.subscheme ℕ :=
    ∑ w : H, Function.locallyFinsuppWithin.single w.val
      (Module.length ↥(J.subscheme.presheaf.stalk w.val)
        ↥(J.subscheme.presheaf.stalk w.val)).toNat
  have hcj := (n9ClosedCompositeCycleEvaluation J.subschemeι j).1 fundamental
  have he := hcj.trans hfund
  refine ⟨hfund, ?_, hcj, he⟩
  have hi : Function.Injective (fun c : AlgebraicCycle R ℕ =>
      AlgebraicCycle.map j
        (fun a : R => topologicalKrullDim ↥(closure ({a} : Set R)))
        (fun b : B.variety.left => topologicalKrullDim ↥(closure ({b} : Set B.variety.left))) c) := by
    intro c d h
    apply Function.locallyFinsuppWithin.ext
    intro y
    have h' := congrArg (fun v : AlgebraicCycle B.variety.left ℕ => v (j y)) h
    have hf : (fun a : R => j a) ⁻¹' ({j y} : Set B.variety.left) = {y} := by
      ext a
      exact j.isClosedEmbedding.injective.eq_iff
    have hw := ((n9ClosedImmersionCyclePushforward j).1 y).2.2
    simp only [AlgebraicCycle.map, Function.locallyFinsupp.map_apply, hf,
      finsum_mem_singleton, hw, Nat.cast_one, mul_one] at h'
    exact h'
  exact hi (he.trans hpush.symm)
