import N9SameClosurePolarizedDegreeOfNat
import N9TerminalSameDegree

open CategoryTheory AlgebraicGeometry in
open scoped Classical in
theorem Q484.Local.n9FixedDegreeEndpoints : ∀ {L A : Type} [AddCommMonoid A] [Field L] [IsAlgClosed L]
    (B : Over (Spec (.of L))) [LocallyOfFiniteType B.hom] [IsSeparated B.hom]
    [CompactSpace B.left] [IsLocallyNoetherian B.left]
    (basisCycle : Set B.left → A) (pairing : A →+ ℤ)
    (hn : ∀ p : B.left, 0 ≤ pairing (basisCycle (closure ({p} : Set B.left))))
    (hzero : ∀ p : B.left, IsClosed ({p} : Set B.left) →
      pairing (basisCycle ({p} : Set B.left)) = Int.ofNat (AlgebraicCycle.degree B.hom
        (Function.locallyFinsuppWithin.single p (1 : ℕ) : AlgebraicCycle B.left ℕ) : ℕ)),
    ∃ d : B.left → ℕ,
      (∀ p, pairing (basisCycle (closure ({p} : Set B.left))) = (d p : ℤ)) ∧
      (∀ (W : Set B.left) (η : B.left), closure ({η} : Set B.left) = W →
        d η = (pairing (basisCycle W)).toNat) ∧
      (∀ (X : Type) (j : X → B.left) (x : X) (q : B.left), j x = q →
        pairing (basisCycle (closure ({j x} : Set B.left))) = (d q : ℤ)) ∧
      ∀ {X H : Type} (ev : X → B.left) (fs : List H)
    (W Z : Set B.left) (cut : H → Set B.left) (V : ℕ → Set B.left)
    (P : ℕ → Finset B.left) (m : ℕ → B.left → ℕ) (l : ℕ → B.left → B.left → ℕ)
    (S T : Finset X) (hit : X → Prop)
    (hW : V 0 = W) (hZ : V fs.length = Z) (hc : IsClosed Z)
    (hV : ∀ i, ∀ hi : i < fs.length, V (i+1) = V i ∩ cut (fs.get ⟨i, hi⟩))
    (h0 : ∀ y, y ∈ W ↔ ∃ p ∈ P 0, y ∈ closure ({p} : Set B.left))
    (hm : ∀ i ≤ fs.length, ∀ p, p ∈ P i ↔ 0 < m i p)
    (hrec : ∀ i < fs.length, ∀ q, m (i+1) q = ∑ p ∈ P i, m i p * l i p q)
    (hcut : ∀ i, ∀ hi : i < fs.length, ∀ p ∈ P i, ∀ y,
      y ∈ closure ({p} : Set B.left) ∩ cut (fs.get ⟨i, hi⟩) ↔
        ∃ q, 0 < l i p q ∧ y ∈ closure ({q} : Set B.left))
    (hS : ∀ x, x ∈ S ↔ ev x ∈ Z) (hT : ∀ x, x ∈ T ↔ x ∈ S ∧ hit x)
    (hdim : topologicalKrullDim Z ≤ 0),
        (∀ q ∈ P fs.length, d q = AlgebraicCycle.degree B.hom
          (Function.locallyFinsuppWithin.single q (1 : ℕ) : AlgebraicCycle B.left ℕ)) ∧
        (∀ q ∈ P fs.length, d q = 1) := by
  intro L A _ _ _ B _ _ _ _ basisCycle pairing hn hzero
  obtain ⟨d, hcast, hd, hgeneric, himage⟩ :=
    Q484.Local.n9SameClosurePolarizedDegreeOfNat B basisCycle pairing hn hzero
  refine ⟨d, hcast, hgeneric, himage, ?_⟩
  intro X H ev fs W Z cut V P m l S T hit hW hZ hc hV h0 hm hrec hcut hS hT hdim
  obtain ⟨_, _, hclosed, hpoint⟩ :=
    Q484.Local.n9TerminalSameDegree B d hd ev fs W Z cut V P m l S T hit
      hW hZ hc hV h0 hm hrec hcut hS hT hdim
  exact ⟨fun q hq => hd q (hclosed q hq), hpoint⟩
