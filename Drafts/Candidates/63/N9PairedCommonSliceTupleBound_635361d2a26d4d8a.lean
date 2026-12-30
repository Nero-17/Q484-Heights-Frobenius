import Mathlib
import N9TerminalSameDegree
import N9ParentUnitPairedTransfer
import N9CommonSliceTupleBound

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 9500000
set_option synthInstance.maxHeartbeats 800000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local in
open scoped CategoryTheory.MonObj Classical in
theorem Q484.Local.n9PairedCommonSliceTupleBound :
∀ {K L : Type} [Field K] [NumberField K] [Field L] [CharZero L] [IsAlgClosed L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ),
    let B := n9FWActualAbelian A s k
    letI : CompactSpace B.variety.left := QuasiCompact.compactSpace_of_compactSpace B.variety.hom
    ∀ (pairing : AlgebraicCycle B.variety.left ℕ →+ ℤ)
    (hn : ∀ p : B.variety.left, 0 ≤ pairing (Function.locallyFinsuppWithin.single p 1))
    (hzero : ∀ p : B.variety.left, IsClosed ({p} : Set B.variety.left) →
      pairing (Function.locallyFinsuppWithin.single p 1) = Int.ofNat
        (AlgebraicCycle.degree B.variety.hom (Function.locallyFinsuppWithin.single p 1) : ℕ)),
    ∃ d : B.variety.left → ℕ,
      (∀ p, pairing (Function.locallyFinsuppWithin.single p 1) = (d p : ℤ)) ∧
      ∀ {H : Type} (W : Set (fwBase A s k)) (hw : IsClosed W) (hi : IsIrreducible W)
    (a N : ℕ) (hN : 0 < N)
    (b : Fin k → (Over.mk s ⟶ A.variety)) (fs : List H) (cut : H → Set (fwBase A s k))
    (Z : Set (fwBase A s k)) (S T : Finset (Fin k → (Over.mk s ⟶ A.variety)))
    (hlen : fs.length ≤ a) (hc : IsClosed Z) (hd : topologicalKrullDim Z ≤ 0)
    (hZ : Z = fs.foldl (fun Y f => Y ∩ cut f) W)
    (hkeep : ∀ x : Fin k → (Over.mk s ⟶ A.variety), (∀ i, (x i)^N = (b i)^N) → (fwEval A s k x ∈ Z ↔ fwEval A s k x ∈ W))
    (hS : ∀ x, x ∈ S ↔ fwEval A s k x ∈ Z)
    (hT : T = S.filter (fun x => ∀ i, (x i)^N = (b i)^N))
    (hclosed : ∀ r : Fin fs.length, IsClosed (cut (fs.get r))),
    let «η» := hi.genericPoint
    closure ({«η»} : Set (fwBase A s k)) = W ∧
    ∃ (C : ℕ → (fwBase A s k) → Finset (fwBase A s k)) (P : ℕ → Finset (fwBase A s k)),
      P 0 = {«η»} ∧
      (∀ i, fs.length ≤ i → ∀ p, C i p = ∅) ∧
      (∀ i, P (i+1) = (P i).biUnion (C i)) ∧
      (∀ i < fs.length, ∀ q, q ∈ P (i+1) ↔ ∃ p ∈ P i, q ∈ C i p) ∧
      (∀ i, ∀ h : i < fs.length, ∀ p,
        let T := closure ({p} : Set (fwBase A s k)) ∩ cut (fs.get ⟨i,h⟩)
        (∀ q : (fwBase A s k), q ∈ C i p ↔ ∃ D ∈ irreducibleComponents ↥T,
          closure ({q} : Set (fwBase A s k)) = (Subtype.val : ↥T → (fwBase A s k)) '' D) ∧
        ∀ y : (fwBase A s k), y ∈ T ↔ ∃ q ∈ C i p, y ∈ closure ({q} : Set (fwBase A s k))) ∧
      ∀ (l : ℕ → (fwBase A s k) → (fwBase A s k) → ℕ),
        (∀ i < fs.length, ∀ p ∈ P i, ∀ q, q ∈ C i p ↔ 0 < l i p q) →
        ∃ m : ℕ → (fwBase A s k) → ℕ,
          m 0 = (fun q => if q = «η» then 1 else 0) ∧ m 0 «η» = 1 ∧
          (∀ i ≤ fs.length, ∀ q, q ∈ P i ↔ 0 < m i q) ∧
          (∀ i < fs.length, ∀ q, m (i+1) q = ∑ p ∈ P i, m i p * l i p q) ∧
          (∀ i, ∀ h : i < fs.length, ∀ p ∈ P i, ∀ y,
            y ∈ closure ({p} : Set (fwBase A s k)) ∩ cut (fs.get ⟨i,h⟩) ↔
              ∃ q, 0 < l i p q ∧ y ∈ closure ({q} : Set (fwBase A s k))) ∧
          (∀ i < fs.length, ∀ q, q ∉ P (i+1) → m (i+1) q = 0) ∧
          (↑(P fs.length) : Set (fwBase A s k)) = Z ∧
          Function.support (m fs.length) = Z ∧
          (∀ q ∈ P fs.length, IsClosed ({q} : Set (fwBase A s k))) ∧
          (∀ q ∈ P fs.length, d q = 1) ∧
          (∀ (G : B.variety.left → Type) [∀ p, AddCommGroup (G p)]
        (cls : ∀ p, (B.variety ⟶ B.variety) → G p) (deg : ∀ p, G p →+ ℤ)
        (hunit : ∀ i < fs.length, ∀ p ∈ P i, deg p (cls p (𝟙 B.variety)) =
          pairing (Function.locallyFinsuppWithin.single p 1)),
        let c := fun (p : B.variety.left) (t : ℤ) => cls p (B.multiplication t)
        (∀ i < fs.length, ∀ p ∈ P i, ∀ x y z : ℤ, c p (x+y+z) + c p x + c p y + c p z =
          c p (x+y) + c p (x+z) + c p (y+z)) →
        (∀ i < fs.length, ∀ p ∈ P i, c p (-1) = c p 1) →
        ∀ (D : ℕ → B.variety.left → AlgebraicCycle B.variety.left ℕ)
          (hcut : ∀ i, ∀ hi : i < fs.length, ∀ p ∈ P i,
            ∃ (X : Scheme.{0}) (j : X → B.variety.left) (x : ↥(C i p) → X)
              (g : H → ∀ q : ↥(C i p), ↥(X.presheaf.stalk (x q))),
              (∀ q : ↥(C i p), j (x q) = q.val) ∧
              (∀ q : ↥(C i p), Function.Injective
                (fun z : ↥(X.presheaf.stalk (x q)) => z * g (fs.get ⟨i, hi⟩) q)) ∧
              (∀ q : ↥(C i p), l i p q.val =
                (Ring.ord ↥(X.presheaf.stalk (x q)) (g (fs.get ⟨i, hi⟩) q)).toNat) ∧
              D i p = (∑ q : ↥(C i p), Function.locallyFinsuppWithin.single (j (x q))
                (Ring.ord ↥(X.presheaf.stalk (x q)) (g (fs.get ⟨i, hi⟩) q)).toNat) ∧
              pairing (D i p) = deg p (c p (N : ℤ))),
    (∀ x, x ∈ T ↔ fwEval A s k x ∈ W ∧ ∀ i, (x i)^N = (b i)^N) ∧
    T.card ≤ d «η» * N^(2*a)) := by
  intro K L _ _ _ _ _ A s k
  let B := n9FWActualAbelian A s k
  letI : CompactSpace B.variety.left := QuasiCompact.compactSpace_of_compactSpace B.variety.hom
  letI : IsLocallyNoetherian B.variety.left :=
    LocallyOfFiniteType.isLocallyNoetherian B.variety.hom
  intro pairing hn hzero
  obtain ⟨d, hpair, transfer⟩ := n9ParentUnitPairedTransfer B pairing hn hzero
  refine ⟨d, hpair, ?_⟩
  intro H W hw hi a N hN b fs cut Z S T hlen hc hd hZ hkeep hS hT hclosed
  obtain ⟨hgen,C,P,hP,hout,hbi,hchildren,hgeom,weights⟩ :=
    n9CommonSliceTupleBound A s k W hw hi d a N hN b fs cut Z S T hlen hc hd hZ hkeep hS hT hclosed
  refine ⟨hgen,C,P,hP,hout,hbi,hchildren,hgeom,?_⟩
  intro l hlocal
  obtain ⟨m,hmzero,hm0,hm,hrec,hcut,hoff,bound⟩ := weights l hlocal
  let V := fun i : ℕ => (fs.take i).foldl (fun Y f => Y ∩ cut f) W
  have hv : ∀ i, ∀ h : i < fs.length, V (i+1) = V i ∩ cut (fs.get ⟨i,h⟩) := by
    intro i h
    unfold V
    rw [List.take_succ_eq_append_getElem h, List.foldl_append] <;> rfl
  have term := n9TerminalSameDegree B.variety d
    (fun p hp => Int.ofNat_inj.mp ((hpair p).symm.trans (hzero p hp)))
    (fwEval A s k) fs W Z cut V P m l S T (fun x => ∀ i, (x i)^N = (b i)^N)
    rfl (by unfold V; rw [List.take_length]; exact hZ.symm) hc hv
    (by intro y; simp only [hP, Finset.mem_singleton, exists_eq_left, hgen])
    hm hrec hcut hS (by intro x; rw [hT, Finset.mem_filter]) hd
  refine ⟨m,hmzero,hm0,hm,hrec,hcut,hoff,term.1,term.2.1,term.2.2.1,term.2.2.2,?_⟩
  intro G inst cls deg hunit
  intro cube symm D hcart
  exact bound term.2.2.2 (transfer fs P C m l N hN G cls deg hunit cube symm D
    hchildren hlocal (fun i h q _ => hrec i h q) hoff term.2.2.1 hcart).1
