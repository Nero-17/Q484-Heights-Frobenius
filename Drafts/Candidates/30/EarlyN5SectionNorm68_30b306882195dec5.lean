import EarlyN5FirstAbsorb57

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 2000000

theorem earlyN5SectionNorm68 {k N M U : ℕ} {Y F : Type} [Fintype Y] [DecidableEq Y]
    (f : (Fin k → Fin N) ↪ F) (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (hy : Fintype.card Y ≤ 2^U) (hn : N^k ≤ 2^U)
    (ha : ∀ i j, ‖A i (f j)‖ ≤ (2 : ℝ)^(M+1))
    (hd : ∀ j i, ‖D (f j) i‖ ≤ (2 : ℝ)^(M+1)) :
    ‖A.submatrix id f‖ ≤ (2 : ℝ)^(U+U+(M+1)) ∧
    ‖D.submatrix f id‖ ≤ (2 : ℝ)^(U+U+(M+1)) ∧
    ((2 : ℝ)^(U+U+(M+1)))^2 = (2 : ℝ)^((U+U+(M+1))*2) := by
  classical
  have hn' : Fintype.card (Fin k → Fin N) ≤ 2^U := by simpa using hn
  have bound {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (T : Matrix I J ℂ) (hi : Fintype.card I ≤ 2^U) (hj : Fintype.card J ≤ 2^U)
      (ht : ∀ i j, ‖T i j‖ ≤ (2 : ℝ)^(M+1)) :
      ‖T‖ ≤ (2 : ℝ)^(U+U+(M+1)) := by
    have hi' : (Fintype.card I : ℝ) ≤ (2 : ℝ)^U := by exact_mod_cast hi
    have hj' : (Fintype.card J : ℝ) ≤ (2 : ℝ)^U := by exact_mod_cast hj
    rw [Matrix.l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    change ‖(EuclideanSpace.equiv I ℂ).symm (T.mulVec x)‖ ≤ _
    have row (i : I) : ‖(T.mulVec x) i‖ ≤ (2 : ℝ)^U * (2^(M+1) * ‖x‖) := by
      change ‖∑ j, T i j * x j‖ ≤ _
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _j : J, (2 : ℝ)^(M+1) * ‖x‖ := by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_mul]
          exact mul_le_mul (ht i j) (PiLp.norm_apply_le x j) (norm_nonneg _) (by positivity)
        _ ≤ _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hj' (by positivity)
    rw [EuclideanSpace.norm_eq]
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ ∑ _i : I, ((2 : ℝ)^U * (2^(M+1) * ‖x‖))^2 := by
        apply Finset.sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (norm_nonneg _) (row i) 2
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have h : (Fintype.card I : ℝ) ≤ ((2 : ℝ)^U)^2 :=
          hi'.trans (by rw [sq]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
        refine (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans ?_
        rw [pow_add (2 : ℝ) (U+U), pow_add (2 : ℝ) U U]
        exact le_of_eq (by ring)
  exact ⟨bound (A.submatrix id f) hy hn' ha, bound (D.submatrix f id) hn' hy hd,
    (pow_mul _ _ _).symm⟩

end Q484.Compression
