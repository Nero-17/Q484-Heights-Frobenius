import Mathlib

open CategoryTheory AlgebraicGeometry in
open scoped Classical in
theorem Q484.Local.n9SameClosurePolarizedDegreeOfNat : ∀ {L A : Type} [Field L] [AddCommMonoid A]
    (B : Over (Spec (.of L))) [CompactSpace B.left]
    (basisCycle : Set B.left → A) (pairing : A →+ ℤ)
    (hn : ∀ p : B.left, 0 ≤ pairing (basisCycle (closure ({p} : Set B.left))))
    (hzero : ∀ p : B.left, IsClosed ({p} : Set B.left) →
      pairing (basisCycle ({p} : Set B.left)) = Int.ofNat (AlgebraicCycle.degree B.hom
        (Function.locallyFinsuppWithin.single p (1 : ℕ) : AlgebraicCycle B.left ℕ) : ℕ)),
    ∃ d : B.left → ℕ,
      (∀ p, pairing (basisCycle (closure ({p} : Set B.left))) = (d p : ℤ)) ∧
      (∀ p : B.left, IsClosed ({p} : Set B.left) →
        d p = AlgebraicCycle.degree B.hom
          (Function.locallyFinsuppWithin.single p (1 : ℕ) : AlgebraicCycle B.left ℕ)) ∧
      (∀ (W : Set B.left) (η : B.left), closure ({η} : Set B.left) = W →
        d η = (pairing (basisCycle W)).toNat) ∧
      (∀ (X : Type) (j : X → B.left) (x : X) (q : B.left), j x = q →
        pairing (basisCycle (closure ({j x} : Set B.left))) = (d q : ℤ)) := by
  intro L A _ _ B _ basisCycle pairing hn hzero
  refine ⟨fun p => (pairing (basisCycle (closure ({p} : Set B.left)))).toNat, ?_, ?_, ?_, ?_⟩
  · intro p
    exact (Int.toNat_of_nonneg (hn p)).symm
  · intro p hp
    change (pairing (basisCycle (closure ({p} : Set B.left)))).toNat = _
    rw [hp.closure_eq, hzero p hp]
    rfl
  · intro W η hη
    change (pairing (basisCycle (closure ({η} : Set B.left)))).toNat = _
    rw [hη]
  · intro X j x q hx
    rw [hx]
    exact (Int.toNat_of_nonneg (hn q)).symm
