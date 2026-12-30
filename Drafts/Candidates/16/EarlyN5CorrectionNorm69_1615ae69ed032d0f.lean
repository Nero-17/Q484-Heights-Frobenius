import Mathlib

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator

theorem earlyN5CorrectionNorm69 {I F K : Type} [Fintype I] [DecidableEq I] [Field K] {s : ℕ}
    (σ : K →+* ℂ) (f : I ↪ F) (C : Fin s → Bool → Matrix F F K)
    (B : ℝ) (hb : 0 ≤ B) (hc : ∀ i b (j k : I), ‖σ (C i b (f j) (f k))‖ ≤ B) :
    let correction := fun i b => ((C i b).map σ).submatrix f f
    (∀ i b, ‖correction i b‖ ≤ (Fintype.card I : ℝ) * B) ∧
    ∀ z : Fin s → Bool, let sampled := fun (_ : Bool) (i : Fin s) => correction i (z i)
                        ∀ i, ‖sampled false i - sampled true i‖ = 0 := by
  intro correction
  constructor
  · intro i b
    let A := correction i b
    change ‖A‖ ≤ _
    rw [Matrix.l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    change ‖(EuclideanSpace.equiv I ℂ).symm (A.mulVec x)‖ ≤ _
    have row (r : I) : ‖(A.mulVec x) r‖ ^ 2 ≤
        ((Fintype.card I : ℝ) * B ^ 2) * ‖x‖ ^ 2 := by
      change ‖∑ j, A r j * x j‖ ^ 2 ≤ _
      have hsum : ‖∑ j, A r j * x j‖ ≤ ∑ j : I, B * ‖x j‖ := by
        refine (norm_sum_le _ _).trans ?_
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hc i b r j) (norm_nonneg _)
      refine (pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans ?_
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => B) (fun j => ‖x j‖)
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h
    rw [EuclideanSpace.norm_eq]
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ ∑ _r : I, ((Fintype.card I : ℝ) * B ^ 2) * ‖x‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro r _
        exact row r
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  · intro z sampled i
    simp [sampled]

end Q484.Compression
