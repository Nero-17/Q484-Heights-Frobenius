import Mathlib

open AlgebraicGeometry Function.locallyFinsuppWithin
open scoped Classical
theorem Q484.Local.n9ParentEvaluationOnChildren
    {B : Scheme.{0}} (C : Finset B) (l d : B → ℕ)
    (pairing : AlgebraicCycle B ℕ →+ ℤ)
    (hd : ∀ q ∈ C, pairing (single q 1) = (d q : ℤ)) :
    let D := (∑ q : ↥C, single q.val (l q.val) : AlgebraicCycle B ℕ)
    pairing D = ((∑ q ∈ C, l q * d q : ℕ) : ℤ) ∧
    ∀ ψ : AlgebraicCycle B ℕ →+ ℤ,
      (∀ q ∈ C, ψ (single q 1) = pairing (single q 1)) →
      ψ D = pairing D := by
  intro D
  have eval (φ : AlgebraicCycle B ℕ →+ ℤ)
      (hφ : ∀ q ∈ C, φ (single q 1) = (d q : ℤ)) :
      φ D = ((∑ q ∈ C, l q * d q : ℕ) : ℤ) := by
    unfold D
    rw [map_sum, ← Finset.sum_attach C (fun q => l q * d q), Nat.cast_sum]
    refine Finset.sum_congr rfl ?_
    intro q _
    have h : (single q.val (l q.val) : AlgebraicCycle B ℕ) =
        l q.val • (single q.val 1 : AlgebraicCycle B ℕ) := by
      apply Function.locallyFinsuppWithin.ext
      intro y
      simp only [coe_nsmul, Pi.smul_apply, single_apply, smul_eq_mul]
      split <;> simp
    rw [h, map_nsmul, hφ q.val q.property, nsmul_eq_mul, Nat.cast_mul]
  exact ⟨eval pairing hd, fun ψ hψ =>
    (eval ψ (fun q hq => (hψ q hq).trans (hd q hq))).trans (eval pairing hd).symm⟩
