import Mathlib

open AlgebraicGeometry Function.locallyFinsuppWithin
open scoped Classical

theorem Q484.Local.n9CartierCycleRegroup :
open AlgebraicGeometry in
open scoped Classical in
∀ {H : Type} (B : Scheme.{0}) (fs : List H)
    (P : ℕ → Finset B) (C : ℕ → B → Finset B)
    (m : ℕ → B → ℕ) (l : ℕ → B → B → ℕ)
    (hchildren : ∀ i < fs.length, ∀ q, q ∈ P (i+1) ↔ ∃ p ∈ P i, q ∈ C i p)
    (hlocal : ∀ i < fs.length, ∀ p ∈ P i, ∀ q, q ∈ C i p ↔ 0 < l i p q)
    (hrec : ∀ i < fs.length, ∀ q, m (i+1) q = ∑ p ∈ P i, m i p * l i p q),
    ∀ i < fs.length,
      let D : AlgebraicCycle B ℕ := ∑ p ∈ P i, ∑ q ∈ C i p,
        (Function.locallyFinsuppWithin.single q (m i p * l i p q) : AlgebraicCycle B ℕ)
      (∀ q : B, D q = m (i+1) q) ∧
      D = ∑ q ∈ P (i+1),
        (Function.locallyFinsuppWithin.single q (m (i+1) q) : AlgebraicCycle B ℕ) := by
  intro H B fs P C m l hchildren hlocal hrec i hi D
  have vanish : ∀ p ∈ P i, ∀ q, q ∉ C i p → l i p q = 0 := by
    intro p hp q hq
    exact Nat.eq_zero_of_not_pos (mt (hlocal i hi p hp q).mpr hq)
  have coeff : ∀ q : B, D q = m (i+1) q := by
    intro q
    rw [hrec i hi q]
    simp only [D, coe_sum, Finset.sum_apply, single_apply, Finset.sum_ite_eq]
    refine Finset.sum_congr rfl ?_
    intro p hp
    by_cases hq : q ∈ C i p
    · simp only [hq, if_true]
    · simp [hq, vanish p hp q hq]
  refine ⟨coeff, Function.locallyFinsuppWithin.ext ?_⟩
  intro q
  rw [coeff]
  simp only [coe_sum, Finset.sum_apply, single_apply, Finset.sum_ite_eq]
  split
  · rfl
  · rename_i hq
    rw [hrec i hi q]
    refine Finset.sum_eq_zero ?_
    intro p hp
    have hn : q ∉ C i p := fun h => hq ((hchildren i hi q).mpr ⟨p, hp, h⟩)
    rw [vanish p hp q hn, mul_zero]
