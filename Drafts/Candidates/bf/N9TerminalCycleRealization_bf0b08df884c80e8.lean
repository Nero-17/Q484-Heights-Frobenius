import Mathlib

open CategoryTheory AlgebraicGeometry Function.locallyFinsuppWithin
open scoped Classical

theorem Q484.Local.n9TerminalCycleRealization :
open CategoryTheory AlgebraicGeometry in
open scoped Classical in
∀ {L H : Type} [Field L] (B : Over (Spec (.of L))) [CompactSpace B.left]
    (fs : List H) (P : ℕ → Finset B.left) (m : ℕ → B.left → ℕ)
    (d : B.left → ℕ) (η : B.left) (N : ℕ)
    (hm : ∀ q, q ∈ P fs.length ↔ 0 < m fs.length q)
    (hd : ∀ q ∈ P fs.length, d q = AlgebraicCycle.degree B.hom
      (Function.locallyFinsuppWithin.single q (1 : ℕ) : AlgebraicCycle B.left ℕ))
    (hinit : (∑ p ∈ P 0, m 0 p * d p) = d η)
    (htransfer : (∑ q ∈ P fs.length, m fs.length q * d q) =
      (∑ p ∈ P 0, m 0 p * d p) * N^(2*fs.length)),
    let D : AlgebraicCycle B.left ℕ := ∑ q ∈ P fs.length,
      (Function.locallyFinsuppWithin.single q (m fs.length q) : AlgebraicCycle B.left ℕ)
    (∀ q : B.left, D q = m fs.length q) ∧
    Function.support (fun q : B.left => D q) = (↑(P fs.length) : Set B.left) ∧
    AlgebraicCycle.degree B.hom D = (∑ q ∈ P fs.length, m fs.length q * d q) ∧
    AlgebraicCycle.degree B.hom D = d η * N^(2*fs.length) := by
  intro L H _ B _ fs P m d η N hm hd hinit htransfer D
  have coeff : ∀ q : B.left, D q = m fs.length q := by
    intro q
    simp only [D, coe_sum, Finset.sum_apply, single_apply, Finset.sum_ite_eq]
    split
    · rfl
    · rename_i h
      exact (Nat.eq_zero_of_not_pos (mt (hm q).mpr h)).symm
  have deg : AlgebraicCycle.degree B.hom D =
      ∑ q ∈ P fs.length, m fs.length q * d q := by
    unfold D
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro q hq
    rw [hd q hq, AlgebraicCycle.degree_single, AlgebraicCycle.degree_single,
      smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  refine ⟨coeff, ?_, deg, deg.trans (htransfer.trans ?_)⟩
  · ext q
    change D q ≠ 0 ↔ q ∈ P fs.length
    rw [coeff, hm, Nat.pos_iff_ne_zero]
  · rw [hinit]
