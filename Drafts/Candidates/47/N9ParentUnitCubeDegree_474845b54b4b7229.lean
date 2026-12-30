import Q484.Geometry.AbelianTopology
import N9SameClosurePolarizedDegreeOfNat
import N9ParentCubeDegreeInputs

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
open CategoryTheory AlgebraicGeometry in
open scoped Classical in
theorem Q484.Local.n9ParentUnitCubeDegree :
∀ {L A : Type} [Field L] [AddCommMonoid A]
    (B : Q484.Geometry.AbelianVariety L) [CompactSpace B.variety.left]
    (basisCycle : Set B.variety.left → A) (pairing : A →+ ℤ)
    (hn : ∀ p : B.variety.left, 0 ≤ pairing (basisCycle (closure ({p} : Set B.variety.left))))
    (hzero : ∀ p : B.variety.left, IsClosed ({p} : Set B.variety.left) →
      pairing (basisCycle ({p} : Set B.variety.left)) = Int.ofNat (AlgebraicCycle.degree B.variety.hom
        (Function.locallyFinsuppWithin.single p (1 : ℕ) : AlgebraicCycle B.variety.left ℕ) : ℕ)),
    ∃ d : B.variety.left → ℕ,
      (∀ p, pairing (basisCycle (closure ({p} : Set B.variety.left))) = (d p : ℤ)) ∧
      (∀ p : B.variety.left, IsClosed ({p} : Set B.variety.left) →
        d p = AlgebraicCycle.degree B.variety.hom
          (Function.locallyFinsuppWithin.single p (1 : ℕ) : AlgebraicCycle B.variety.left ℕ)) ∧
      (∀ (W : Set B.variety.left) (η : B.variety.left), closure ({η} : Set B.variety.left) = W →
        d η = (pairing (basisCycle W)).toNat) ∧
      (∀ (X : Type) (j : X → B.variety.left) (x : X) (q : B.variety.left), j x = q →
        pairing (basisCycle (closure ({j x} : Set B.variety.left))) = (d q : ℤ)) ∧
      ∀ {H : Type} (fs : List H) (P : ℕ → Finset B.variety.left) (N : ℕ)
        (G : B.variety.left → Type) [∀ p, AddCommGroup (G p)]
        (cls : ∀ p, (B.variety ⟶ B.variety) → G p)
        (deg : ∀ p, G p →+ ℤ)
        (hunit : ∀ i < fs.length, ∀ p ∈ P i, deg p (cls p (𝟙 B.variety)) =
          pairing (basisCycle (closure ({p} : Set B.variety.left)))),
        let c := fun (_ : ℕ) (p : B.variety.left) (t : ℤ) => cls p (B.multiplication t)
        (∀ i < fs.length, ∀ p ∈ P i, ∀ x y z : ℤ,
          c i p (x+y+z) + c i p x + c i p y + c i p z =
            c i p (x+y) + c i p (x+z) + c i p (y+z)) →
        (∀ i < fs.length, ∀ p ∈ P i, c i p (-1) = c i p 1) →
        let M := fun i p (t : ℕ) => deg p (c i p (t : ℤ))
        (∀ i < fs.length, ∀ p ∈ P i, M i p 0 = 0) ∧
        (∀ i < fs.length, ∀ p ∈ P i, M i p 1 = (d p : ℤ)) ∧
        (∀ i < fs.length, ∀ p ∈ P i, ∀ t : ℕ, t + 2 ≤ N →
          M i p (t+2) + M i p t = 2 * M i p (t+1) + 2 * (d p : ℤ)) := by
  intro L A _ _ B _ basisCycle pairing hn hzero
  obtain ⟨d,hbase,hclosed,hgen,himage⟩ :=
    Q484.Local.n9SameClosurePolarizedDegreeOfNat B.variety basisCycle pairing hn hzero
  refine ⟨d,hbase,hclosed,hgen,himage,?_⟩
  intro H fs P N G inst cls deg hunit
  let c := fun (_ : ℕ) (p : B.variety.left) (t : ℤ) => cls p (B.multiplication t)
  have hmul : B.multiplication (1 : ℤ) = 𝟙 B.variety := by
    unfold Q484.Geometry.AbelianVariety.multiplication
    rw [one_zsmul]
    rfl
  have hdegree : ∀ i < fs.length, ∀ p ∈ P i, deg p (c i p 1) = (d p : ℤ) := by
    intro i hi p hp
    change deg p (cls p (B.multiplication 1)) = _
    rw [hmul]
    exact (hunit i hi p hp).trans (hbase p)
  intro hcube hsymm
  exact Q484.Local.n9ParentCubeDegreeInputs fs P d N (fun _ => G) c
    (fun _ => deg) hcube hsymm hdegree
