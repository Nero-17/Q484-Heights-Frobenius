import Mathlib
import N9CommonSliceTupleBound
import N9TerminalSameDegree
import N9ActualLayerPairedDegree
import N9FixedProductReverseKernelEta555
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 9500000
set_option synthInstance.maxHeartbeats 800000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local in
open scoped CategoryTheory.MonObj Classical in
theorem Q484.Local.n9PairedChartKernelDirect :
open Q484.Projection.ProjectiveChart AlgebraicGeometry.Scheme.IdealSheafData in
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local in
open scoped CategoryTheory.MonObj Classical in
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
      ∀ (W : Set (fwBase A s k)) (a : ℕ) (hw : IsClosed W) (hi : IsIrreducible W)
        (hdim : topologicalKrullDim W = a),
      let «η» := hi.genericPoint
    letI : GrpObj (fwRepresentedBase A s k) := fwRepresentedGroup A s k
    letI : IsCommMonObj (fwRepresentedBase A s k) := fwRepresentedComm A s k
    let I := vanishingIdeal (X := fwBase A s k) ⟨W, hw⟩
    let ZW := Over.mk (I.subschemeι ≫ (fwRepresentedBase A s k).hom)
    let j : ZW ⟶ fwRepresentedBase A s k := Over.homMk I.subschemeι rfl
    let E := (fwProductEquiv A s k).symm.trans (fwPointEquiv A s k)
    ∀ (N : ℕ) (hN : 0 < N) (b : fieldSource L ⟶ fwRepresentedBase A s k)
      (hM : A.MilneFiniteFlat) {J : Type} [LocallyOfFiniteType B.variety.hom]
      (e : B.variety.left ⟶ space J L) [IsClosedImmersion e]
      (fs : List ↥(grading J L 1)),
      letI := MvPolynomial.weightedGradedAlgebra L (1 : J → ℕ)
      let F := (B.multiplication (N : ℤ)).left ≫ e
      let cut := fun f : grading J L 1 =>
        F ⁻¹' (↑(Proj.basicOpen (grading J L) f.val) : Set (space J L))ᶜ
      ∀ (Z : Set (fwBase A s k)) (S T : Finset (Fin k → (Over.mk s ⟶ A.variety)))
    (hlen : fs.length ≤ a) (hc : IsClosed Z) (hd : topologicalKrullDim Z ≤ 0)
    (hZ : Z = fs.foldl (fun Y f => Y ∩ cut f) W)
    (hkeep : ∀ x : Fin k → (Over.mk s ⟶ A.variety), (∀ i, (x i)^N = ((E.symm b) i)^N) → (fwEval A s k x ∈ Z ↔ fwEval A s k x ∈ W))
    (hS : ∀ x, x ∈ S ↔ fwEval A s k x ∈ Z)
    (hT : T = S.filter (fun x => ∀ i, (x i)^N = ((E.symm b) i)^N))
    (hclosed : ∀ r : Fin fs.length, IsClosed (cut (fs.get r))),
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
      ((∀ r : Fin fs.length, ∀ p ∈ P r.val,
        ¬ closure ({p} : Set B.variety.left) ⊆ cut (fs.get r)) →
        ∃ (i : B.variety.left → J), (∀ q, F q ∈ U L (i q)) ∧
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
                    let g := fun (f : ↥(grading J L 1)) (q : ↥children) =>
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
          (∀ (G : fwBase A s k → Type) [∀ p, AddCommGroup (G p)]
        (cls : ∀ p, (B.variety ⟶ B.variety) → G p) (deg : ∀ p, G p →+ ℤ)
        (hunit : ∀ i < fs.length, ∀ p ∈ P i, deg p (cls p (𝟙 B.variety)) =
          pairing (Function.locallyFinsuppWithin.single p 1)),
        let c := fun (p : B.variety.left) (t : ℤ) => cls p (B.multiplication t)
        (∀ i < fs.length, ∀ p ∈ P i, ∀ x y z : ℤ, c p (x+y+z) + c p x + c p y + c p z =
          c p (x+y) + c p (x+z) + c p (y+z)) →
        (∀ i < fs.length, ∀ p ∈ P i, c p (-1) = c p 1) →
        (∀ n < fs.length, ∀ p ∈ P n, pairing (D n p) = deg p (c p (N : ℤ))) →
        (∀ x, x ∈ T ↔ fwEval A s k x ∈ W ∧ ∀ i, (x i)^N = ((E.symm b) i)^N) ∧
        T.card ≤ d «η» * N^(2*a) ∧
      (∀ y, y ∈ T.map E.toEmbedding ↔ (∃ z : fieldSource L ⟶ ZW, z ≫ j = y) ∧
        ∃ v : fieldSource L ⟶ fwRepresentedBase A s k, v^N = 1 ∧ y = b * v) ∧
      (T.map E.toEmbedding).card ≤ d «η» * N^(2*a))) := by
  intro K L _ _ _ _ _ A s k B
  letI : CompactSpace B.variety.left := QuasiCompact.compactSpace_of_compactSpace B.variety.hom
  letI : IsLocallyNoetherian B.variety.left :=
    LocallyOfFiniteType.isLocallyNoetherian B.variety.hom
  intro pairing hn hzero
  let d := fun p : B.variety.left => (pairing (Function.locallyFinsuppWithin.single p 1)).toNat
  have hpair : ∀ p, pairing (Function.locallyFinsuppWithin.single p 1) = (d p : ℤ) :=
    fun p => (Int.toNat_of_nonneg (hn p)).symm
  refine ⟨d, hpair, ?_⟩
  intro W a hw hi hdim eta0
  letI : GrpObj (fwRepresentedBase A s k) := fwRepresentedGroup A s k
  letI : IsCommMonObj (fwRepresentedBase A s k) := fwRepresentedComm A s k
  intro I ZW j E N hN b hM J hft e he fs F cut Z S T hlen hc hd hZ hkeep hS hT hclosed
  letI := MvPolynomial.weightedGradedAlgebra L (1 : J → ℕ)
  obtain ⟨hgen,C,P,hP,hout,hbi,hchildren,hgeom,weights⟩ :=
    n9CommonSliceTupleBound A s k W hw hi d a N hN (E.symm b) fs cut Z S T
      hlen hc hd hZ hkeep hS hT hclosed
  refine ⟨C,P,hP,hout,hbi,hchildren,hgeom,?_⟩
  intro havoid
  have terminal : (∀ p ∈ P fs.length, IsClosed ({p} : Set B.variety.left)) ∧
      (∀ p ∈ P fs.length, d p = 1) := by
    let indicator := fun (i : ℕ) (p q : fwBase A s k) => if q ∈ C i p then 1 else (0 : ℕ)
    obtain ⟨m,_,_,hm,hrec,hcut,_,_⟩ := weights indicator (by
      intro i _ p _ q
      by_cases h : q ∈ C i p <;> simp [indicator,h])
    let V := fun i : ℕ => (fs.take i).foldl (fun Y f => Y ∩ cut f) W
    have hv : ∀ i, ∀ h : i < fs.length, V (i+1) = V i ∩ cut (fs.get ⟨i,h⟩) := by
      intro i h
      unfold V
      rw [List.take_succ_eq_append_getElem h, List.foldl_append] <;> rfl
    exact (n9TerminalSameDegree B.variety d
      (fun p hp => Int.ofNat_inj.mp ((hpair p).symm.trans (hzero p hp)))
      (fwEval A s k) fs W Z cut V P m indicator S T (fun x => ∀ i, (x i)^N = ((E.symm b) i)^N)
      rfl (by unfold V; rw [List.take_length]; exact hZ.symm) hc hv
      (by intro y; simp only [hP, Finset.mem_singleton, exists_eq_left, hgen])
      hm hrec hcut hS (by intro x; rw [hT, Finset.mem_filter]) hd).2.2
  obtain ⟨dN, hNpair, layers⟩ :=
    n9ActualLayerPairedDegree (I := J) A s k N hM hN pairing hn hzero
  have heq : dN = d := funext fun p => Int.ofNat_inj.mp ((hNpair p).symm.trans (hpair p))
  rw [heq] at layers
  obtain ⟨i, hiChart, l, hlocal, hparents, _, _, _, _, _, calibration⟩ :=
    layers e fs P C eta0 hbi havoid (fun r p _ => (hgeom r.val r.isLt p).1) terminal.1
      (fun l hl => by
        obtain ⟨m,_,hm0,hm,hr,_,_,_⟩ := weights l hl
        exact ⟨m,hm0,hm,hr⟩)
  refine ⟨i, hiChart, l, hlocal, ?_⟩
  intro D
  refine ⟨hparents, ?_⟩
  intro G inst cls deg hunit c cube symm hcal
  obtain ⟨_,_,_,_,_,_,_,bound⟩ := weights l hlocal
  obtain ⟨hmem,hcard⟩ := bound terminal.2 (calibration G cls deg hunit cube symm hcal).1
  exact ⟨hmem,hcard,n9FixedProductReverseKernelEta555 A s k W a hw hi hdim eta0 hgen d
    N hN b T hmem hcard⟩
