import Mathlib
import N9ParentHstepDifference
import N9CartierCycleRegroup

open AlgebraicGeometry Function.locallyFinsuppWithin Q484.Local
open scoped Classical
set_option maxHeartbeats 1800000 in
theorem Q484.Local.n9CartierPairedCycle :
open AlgebraicGeometry in
open scoped Classical in
∀ {H : Type} (B : Scheme.{0}) (fs : List H)
    (P : ℕ → Finset B) (C : ℕ → B → Finset B)
    (m : ℕ → B → ℕ) (l : ℕ → B → B → ℕ) (d : B → ℕ)
    (N : ℕ) (M : ℕ → B → ℕ → ℤ)
    (D : ℕ → B → AlgebraicCycle B ℕ) (pairing : AlgebraicCycle B ℕ →+ ℤ)
    (hchildren : ∀ i < fs.length, ∀ q, q ∈ P (i+1) ↔ ∃ p ∈ P i, q ∈ C i p)
    (hlocal : ∀ i < fs.length, ∀ p ∈ P i, ∀ q, q ∈ C i p ↔ 0 < l i p q)
    (hrec : ∀ i < fs.length, ∀ q, m (i+1) q = ∑ p ∈ P i, m i p * l i p q)
    (hzero : ∀ i < fs.length, ∀ p ∈ P i, M i p 0 = 0)
    (hone : ∀ i < fs.length, ∀ p ∈ P i, M i p 1 = (d p : ℤ))
    (hdiff : ∀ i < fs.length, ∀ p ∈ P i, ∀ t : ℕ, t + 2 ≤ N →
      M i p (t+2) + M i p t = 2 * M i p (t+1) + 2 * (d p : ℤ))
    (hcut : ∀ i, ∀ hi : i < fs.length, ∀ p ∈ P i,
      ∃ (X : Scheme.{0}) (j : X → B) (x : ↥(C i p) → X)
        (g : H → ∀ q : ↥(C i p), ↥(X.presheaf.stalk (x q))),
        (∀ q : ↥(C i p), j (x q) = q.val) ∧
        (∀ q : ↥(C i p), l i p q.val =
          (Ring.ord ↥(X.presheaf.stalk (x q)) (g (fs.get ⟨i, hi⟩) q)).toNat) ∧
        D i p = (∑ q : ↥(C i p), Function.locallyFinsuppWithin.single (j (x q))
          (Ring.ord ↥(X.presheaf.stalk (x q)) (g (fs.get ⟨i, hi⟩) q)).toNat) ∧
        pairing (D i p) = M i p N),
    ∀ i < fs.length,
      let Z : AlgebraicCycle B ℕ := ∑ p ∈ P i, m i p • D i p
      (∀ q : B, Z q = m (i+1) q) ∧
      Z = (∑ q ∈ P (i+1), Function.locallyFinsuppWithin.single q (m (i+1) q)) ∧
      pairing Z = ((N^2 * (∑ p ∈ P i, m i p * d p) : ℕ) : ℤ) := by
  intro H B fs P C m l d N M D pairing hchildren hlocal hrec hzero hone hdiff hcut i hi Z
  have quad := (n9ParentHstepDifference fs P d N M hzero hone hdiff).2
  have grouped := n9CartierCycleRegroup B fs P C m l hchildren hlocal hrec i hi
  have eqZ : Z = ∑ p ∈ P i, ∑ q ∈ C i p,
      (single q (m i p * l i p q) : AlgebraicCycle B ℕ) := by
    unfold Z
    refine Finset.sum_congr rfl ?_
    intro p hp
    obtain ⟨X, j, x, g, hj, hl, hD, _⟩ := hcut i hi p hp
    rw [hD, Finset.smul_sum]
    rw [← Finset.sum_attach (C i p) (fun q => (single q (m i p * l i p q) : AlgebraicCycle B ℕ))]
    refine Finset.sum_congr rfl ?_
    intro q _
    rw [hj q, ← hl q]
    apply Function.locallyFinsuppWithin.ext
    intro y
    simp only [coe_nsmul, Pi.smul_apply, single_apply, smul_eq_mul]
    split <;> simp
  refine ⟨?_, ?_, ?_⟩
  · rw [eqZ]
    exact grouped.1
  · rw [eqZ]
    exact grouped.2
  · unfold Z
    rw [map_sum, Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl ?_
    intro p hp
    obtain ⟨_, _, _, _, _, _, _, hpair⟩ := hcut i hi p hp
    rw [map_nsmul, hpair, quad i hi p hp, nsmul_eq_mul]
    push_cast
    ring
