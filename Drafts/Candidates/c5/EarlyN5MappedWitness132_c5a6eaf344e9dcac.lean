import Q484.Corners.JointPerturb
import Q484.Smooth.LetterWitness
namespace Q484.Corners
open Q484.Smooth
open scoped Classical
set_option maxHeartbeats 6000000

theorem earlyN5MappedWitness132 {K X : Type} [Field K] [Fintype X] [DecidableEq X]
    {m k R N : ℕ} (hN : 0 < N) (hR : 2 ≤ R) (τ : K →+* ℂ)
    (Z : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix X X K)
    (P : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix X X ℂ)
    (tol : ℝ) (htol : 0 ≤ tol)
    (shift : ∀ f : Fin k → ℤ, boundedLetter m (.inl f) →
      ∃ M : Matrix X X ℂ,
        2 * R^3 * (∑ i, (f i).natAbs) ≤ N ∧
        2 * R^3 * ((Z (.inl f)).map τ - M).rank ≤ Fintype.card X ∧
        (M - P (.inl f)).rank * N ≤ Fintype.card X * ∑ i, (f i).natAbs)
    (mask : ∀ a : Finset (Fin k), boundedLetter m (.inr a) →
      ∃ E : Matrix X X ℂ, ((Z (.inr a)).map τ - E - P (.inr a)).rank ≤ Fintype.card X / R^3 ∧
        ∀ i j, ‖E i j‖ ≤ tol) :
    ∃ L E : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix X X ℂ,
      (∀ l, boundedLetter m l → (Z l).map τ = P l + L l + E l) ∧
      (∀ l, boundedLetter m l → ∀ i j, ‖E l i j‖ ≤ tol) ∧
      ∀ d : Fin k → ℤ,
        ((digitLetters m d).map fun l => (L l).rank).sum ≤ k * (3 * 2^k) * (Fintype.card X / R^3) := by
  apply letterWitness τ P Z (Fintype.card X / R^3) tol
  intro l hl
  cases l with
  | inl f =>
    obtain ⟨M,hf,hz,hp⟩ := shift f hl
    have hb : 2 * R^3 * (M - P (.inl f)).rank ≤ Fintype.card X := by
      apply Nat.le_of_mul_le_mul_right _ hN
      rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ hp).trans (by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 * R^3), Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ hf)
    refine ⟨((Z (.inl f)).map τ - M) + (M - P (.inl f)), 0, by abel, ?_,
      by intro i j; simpa using htol⟩
    apply (Q484.Tensor.rankSumBound _ _).trans
    apply (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < R) 3)).mpr
    rw [Nat.add_mul, Nat.mul_comm _ (R^3), Nat.mul_comm (M - P (.inl f)).rank]
    rw [Nat.mul_assoc] at hz hb
    omega
  | inr a =>
    obtain ⟨E,hr,he⟩ := mask a hl
    exact ⟨(Z (.inr a)).map τ - E - P (.inr a), E, by abel, hr, he⟩
end Q484.Corners
