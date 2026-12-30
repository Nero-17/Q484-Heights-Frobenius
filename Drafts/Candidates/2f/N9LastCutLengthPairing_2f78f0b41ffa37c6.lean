import Mathlib

open CategoryTheory AlgebraicGeometry in
open scoped Classical in
theorem Q484.Local.n9LastCutLengthPairing : ∀ {L H : Type} [Field L] (B : Over (Spec (.of L))) [CompactSpace B.left]
    (fs : List H) (P : ℕ → Finset B.left) (C : ℕ → B.left → Finset B.left)
    (m : ℕ → B.left → ℕ) (l : ℕ → B.left → B.left → ℕ) (d : B.left → ℕ)
    (i : ℕ) (hi : i + 1 = fs.length)
    (hc : ∀ q, q ∈ P (i+1) ↔ ∃ p ∈ P i, q ∈ C i p)
    (hl : ∀ p ∈ P i, ∀ q, q ∈ C i p ↔ 0 < l i p q)
    (hr : ∀ q, m (i+1) q = ∑ p ∈ P i, m i p * l i p q)
    (hd : ∀ q ∈ P fs.length, d q = 1)
    (hs : ∀ q ∈ P fs.length, ∀ r : ℕ, AlgebraicCycle.degree B.hom
      (Function.locallyFinsuppWithin.single q r : AlgebraicCycle B.left ℕ) = r),
    (∀ p ∈ P i, (∑ q ∈ C i p, AlgebraicCycle.degree B.hom
      (Function.locallyFinsuppWithin.single q (l i p q) : AlgebraicCycle B.left ℕ)) =
      ∑ q ∈ P (i+1), l i p q * d q) ∧
    (∑ q ∈ P fs.length, AlgebraicCycle.degree B.hom
      (Function.locallyFinsuppWithin.single q (m fs.length q) : AlgebraicCycle B.left ℕ)) =
      ∑ p ∈ P i, m i p * ∑ q ∈ C i p, AlgebraicCycle.degree B.hom
        (Function.locallyFinsuppWithin.single q (l i p q) : AlgebraicCycle B.left ℕ) := by
  intro L H _ B _ fs P C m l d i hi hc hl hr hd hs
  classical
  rw [← hi] at hd hs ⊢
  have hp : ∀ p ∈ P i, (∑ q ∈ C i p, AlgebraicCycle.degree B.hom
      (Function.locallyFinsuppWithin.single q (l i p q) : AlgebraicCycle B.left ℕ)) =
      ∑ q ∈ P (i+1), l i p q := by
    intro p h
    have hsub : C i p ⊆ P (i+1) := fun q hq => (hc q).2 ⟨p, h, hq⟩
    refine Eq.trans ?_ (Finset.sum_subset hsub ?_)
    · exact Finset.sum_congr rfl fun q hq => hs q (hsub hq) _
    · intro q _ hq
      exact Nat.eq_zero_of_not_pos (fun hpos => hq ((hl p h q).2 hpos))
  constructor
  · intro p h
    rw [hp p h]
    exact Finset.sum_congr rfl fun q hq => by rw [hd q hq, mul_one]
  · calc
      _ = ∑ q ∈ P (i+1), ∑ p ∈ P i, m i p * l i p q :=
        Finset.sum_congr rfl fun q hq => (hs q hq _).trans (hr q)
      _ = ∑ p ∈ P i, ∑ q ∈ P (i+1), m i p * l i p q := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun p h => by rw [hp p h, Finset.mul_sum]
