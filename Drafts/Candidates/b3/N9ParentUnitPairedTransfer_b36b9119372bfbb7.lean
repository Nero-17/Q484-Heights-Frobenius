import Mathlib
import N9ParentUnitCubeDegree
import N9ParentCutTransfer
import N9CartierPairedCycle
import N9ClosedSingletonDegree
open CategoryTheory AlgebraicGeometry Function.locallyFinsuppWithin Q484.Local
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
theorem Q484.Local.n9ParentUnitPairedTransfer :
open CategoryTheory AlgebraicGeometry in
open scoped Classical in
∀ {L : Type} [Field L] [IsAlgClosed L] (B : Q484.Geometry.AbelianVariety L)
    [CompactSpace B.variety.left] [LocallyOfFiniteType B.variety.hom] [IsSeparated B.variety.hom]
    (pairing : AlgebraicCycle B.variety.left ℕ →+ ℤ)
    (hn : ∀ p : B.variety.left, 0 ≤ pairing (Function.locallyFinsuppWithin.single p 1))
    (hzero : ∀ p : B.variety.left, IsClosed ({p} : Set B.variety.left) →
      pairing (Function.locallyFinsuppWithin.single p 1) = Int.ofNat
        (AlgebraicCycle.degree B.variety.hom (Function.locallyFinsuppWithin.single p 1) : ℕ)),
    ∃ d : B.variety.left → ℕ,
      (∀ p, pairing (Function.locallyFinsuppWithin.single p 1) = (d p : ℤ)) ∧
      ∀ {H : Type} (fs : List H) (P : ℕ → Finset B.variety.left)
        (C : ℕ → B.variety.left → Finset B.variety.left)
        (m : ℕ → B.variety.left → ℕ) (l : ℕ → B.variety.left → B.variety.left → ℕ)
        (N : ℕ) (hN : 0 < N)
        (G : B.variety.left → Type) [∀ p, AddCommGroup (G p)]
        (cls : ∀ p, (B.variety ⟶ B.variety) → G p) (deg : ∀ p, G p →+ ℤ)
        (hunit : ∀ i < fs.length, ∀ p ∈ P i, deg p (cls p (𝟙 B.variety)) =
          pairing (Function.locallyFinsuppWithin.single p 1)),
        let c := fun (p : B.variety.left) (t : ℤ) => cls p (B.multiplication t)
        (∀ i < fs.length, ∀ p ∈ P i, ∀ x y z : ℤ, c p (x+y+z) + c p x + c p y + c p z =
          c p (x+y) + c p (x+z) + c p (y+z)) →
        (∀ i < fs.length, ∀ p ∈ P i, c p (-1) = c p 1) →
        ∀ (D : ℕ → B.variety.left → AlgebraicCycle B.variety.left ℕ)
          (hchildren : ∀ i < fs.length, ∀ q, q ∈ P (i+1) ↔ ∃ p ∈ P i, q ∈ C i p)
          (hlocal : ∀ i < fs.length, ∀ p ∈ P i, ∀ q, q ∈ C i p ↔ 0 < l i p q)
          (hon : ∀ i < fs.length, ∀ q ∈ P (i+1), m (i+1) q = ∑ p ∈ P i, m i p * l i p q)
          (hoff : ∀ i < fs.length, ∀ q, q ∉ P (i+1) → m (i+1) q = 0)
          (hc : ∀ q ∈ P fs.length, IsClosed ({q} : Set B.variety.left))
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
          (∀ i < fs.length, ∀ p ∈ P i, (∑ q ∈ P (i+1), l i p q * d q) = N^2 * d p) ∧
          (∑ q ∈ P fs.length, m fs.length q * d q) =
            (∑ p ∈ P 0, m 0 p * d p) * N^(2*fs.length) ∧
          ∀ i < fs.length,
            let Z : AlgebraicCycle B.variety.left ℕ := ∑ p ∈ P i, m i p • D i p
            (∀ q : B.variety.left, Z q = m (i+1) q) ∧
            Z = (∑ q ∈ P (i+1), Function.locallyFinsuppWithin.single q (m (i+1) q)) ∧
            pairing Z = ((N^2 * (∑ p ∈ P i, m i p * d p) : ℕ) : ℤ) := by
  intro L _ _ B _ _ _ pairing hn hzero
  let point := fun p : B.variety.left => (single p 1 : AlgebraicCycle B.variety.left ℕ)
  let cl := fun p : B.variety.left => closure ({p} : Set B.variety.left)
  have hinj : Function.Injective cl := fun _ _ h => (inseparable_iff_closure_eq.mpr h).eq
  let basis := Function.extend cl point (fun _ => 0)
  have hb (p : B.variety.left) : basis (closure ({p} : Set B.variety.left)) = point p :=
    hinj.extend_apply point (fun _ => 0) p
  have hn' : ∀ p : B.variety.left, 0 ≤ pairing (basis (closure ({p} : Set B.variety.left))) := by
    intro p
    rw [hb]
    exact hn p
  have hz' : ∀ p : B.variety.left, IsClosed ({p} : Set B.variety.left) →
      pairing (basis {p}) = Int.ofNat (AlgebraicCycle.degree B.variety.hom (point p) : ℕ) := by
    intro p hp
    have h := hb p
    rw [hp.closure_eq] at h
    rw [h]
    exact hzero p hp
  obtain ⟨d, hbase, hclosed, _, _, hcube⟩ :=
    n9ParentUnitCubeDegree B basis pairing hn' hz'
  have hd (p : B.variety.left) : pairing (point p) = (d p : ℤ) :=
    (congrArg pairing (hb p)).symm.trans (hbase p)
  refine ⟨d, hd, ?_⟩
  intro H fs P C m l N hN G inst cls deg hunit c law symm D hchildren hlocal hon hoff hc hcut
  have hu : ∀ i < fs.length, ∀ p ∈ P i, deg p (cls p (𝟙 B.variety)) =
      pairing (basis (closure ({p} : Set B.variety.left))) := by
    intro i hi p hp
    rw [hb]
    exact hunit i hi p hp
  obtain ⟨h0, h1, hdiff⟩ := hcube fs P N G cls deg hu law symm
  let M := fun (_ : ℕ) (p : B.variety.left) (t : ℕ) => deg p (c p (t : ℤ))
  have hpoint : ∀ q ∈ P fs.length, d q = 1 := by
    intro q hq
    exact (hclosed q (hc q hq)).trans ((n9ClosedSingletonDegree B.variety (P fs.length) hc q hq).2 1)
  have hrec : ∀ i < fs.length, ∀ q, m (i+1) q = ∑ p ∈ P i, m i p * l i p q := by
    intro i hi q
    by_cases hq : q ∈ P (i+1)
    · exact hon i hi q hq
    rw [hoff i hi q hq]
    symm
    apply Finset.sum_eq_zero
    intro p hp
    have hl : ¬ 0 < l i p q := fun h => hq ((hchildren i hi q).mpr ⟨p,hp,(hlocal i hi p hp q).mpr h⟩)
    rw [Nat.eq_zero_of_not_pos hl, mul_zero]
  have ht := n9ParentCutTransfer fs P C l d N M point pairing hchildren hlocal m fs.length
      le_rfl hN hon hpoint h0 h1 hdiff
  have htransfer : (∀ i < fs.length, ∀ p ∈ P i, (∑ q ∈ P (i+1), l i p q * d q) = N^2 * d p) ∧
        (∑ q ∈ P fs.length, m fs.length q * d q) =
          (∑ p ∈ P 0, m 0 p * d p) * N^(2*fs.length)  := by
    apply ht
    intro i hi p hp
    obtain ⟨X,j,x,g,hj,hr,hl,hD,hpair⟩ := hcut i hi p hp
    refine ⟨X,j,x,g (fs.get ⟨i,hi⟩),g,hj,fun _ => rfl,hr,hl,?_,?_⟩
    · intro q
      rw [hj q]
      exact hd _
    · refine hpair.symm.trans (congrArg pairing ?_)
      rw [hD]
      refine Finset.sum_congr rfl ?_
      intro q _
      apply Function.locallyFinsuppWithin.ext
      intro y
      simp only [point, coe_nsmul, Pi.smul_apply, single_apply, smul_eq_mul]
      split <;> simp
  refine ⟨htransfer.1, htransfer.2, ?_⟩
  have hz := n9CartierPairedCycle B.variety.left fs P C m l d N M D pairing hchildren hlocal
      hrec h0 h1 hdiff
  have hlayers : ∀ i < fs.length,
        let Z : AlgebraicCycle B.variety.left ℕ := ∑ p ∈ P i, m i p • D i p
        (∀ q : B.variety.left, Z q = m (i+1) q) ∧
        Z = (∑ q ∈ P (i+1), single q (m (i+1) q)) ∧
        pairing Z = ((N^2 * (∑ p ∈ P i, m i p * d p) : ℕ) : ℤ) := by
      apply hz
      intro i hi p hp
      obtain ⟨X,j,x,g,hj,_,hl,hD,hpair⟩ := hcut i hi p hp
      exact ⟨X,j,x,g,hj,hl,hD,hpair⟩
  exact hlayers
