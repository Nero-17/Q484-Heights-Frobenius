import N9TerminalWeightSupport
import N9TerminalSingletonClosed
import N9ClosedSingletonDegree

open CategoryTheory AlgebraicGeometry
open scoped Classical

theorem Q484.Local.n9TerminalSameDegree :
open CategoryTheory AlgebraicGeometry in
open scoped Classical in
∀ {L X H : Type} [Field L] [IsAlgClosed L]
    (B : Over (Spec (.of L))) [LocallyOfFiniteType B.hom] [IsSeparated B.hom]
    [CompactSpace B.left] [IsLocallyNoetherian B.left]
    (d : B.left → ℕ)
    (hd : ∀ p : B.left, IsClosed ({p} : Set B.left) →
      d p = AlgebraicCycle.degree B.hom
        (Function.locallyFinsuppWithin.single p (1 : ℕ) : AlgebraicCycle B.left ℕ))
    (ev : X → B.left) (fs : List H)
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
    (↑(P fs.length) : Set B.left) = Z ∧
    Function.support (m fs.length) = Z ∧
    (∀ p ∈ P fs.length, IsClosed ({p} : Set B.left)) ∧
    (∀ p ∈ P fs.length, d p = 1) := by
  intro L X H _ _ B _ _ _ _ d hd ev fs W Z cut V P m l S T hit
    hW hZ hc hV h0 hm hrec hcut hS hT hdim
  have hclosed := Q484.Local.n9TerminalSingletonClosed (X := B.left) Z hc hdim
  have hs := Q484.Local.n9TerminalWeightSupport ev fs W Z cut V P m l S T hit
    hW hZ hc hV h0 hm hrec hcut hclosed hS hT
  have hpclosed : ∀ p ∈ P fs.length, IsClosed ({p} : Set B.left) := by
    intro p hp
    apply hclosed p
    rw [← hs.2.1]
    exact hp
  refine ⟨hs.2.1, hs.2.2.2.1, hpclosed, ?_⟩
  intro p hp
  exact (hd p (hpclosed p hp)).trans
    ((Q484.Local.n9ClosedSingletonDegree B (P fs.length) hpclosed p hp).2 1)
