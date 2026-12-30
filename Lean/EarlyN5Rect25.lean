import Mathlib

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator

private theorem rectEntryBound25 {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (M : Matrix U V ℂ) (B : ℝ) (hb : 0 ≤ B) (h : ∀ i j, ‖M i j‖ ≤ B) :
    ‖M‖ ≤ Real.sqrt (Fintype.card U) * (Real.sqrt (Fintype.card V) * B) := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have row (i : U) :
      ‖∑ j, M i j * x j‖ ≤ Real.sqrt (Fintype.card V) * B * ‖x‖ := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul]
    refine (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun j => ‖M i j‖) (fun j => ‖x j‖)).trans ?_
    rw [← EuclideanSpace.norm_eq x]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
    calc
      _ ≤ Real.sqrt (∑ _j : V, B ^ 2) := Real.sqrt_le_sqrt
        (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h i j) 2)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Real.sqrt_mul (by positivity), Real.sqrt_sq hb]
  rw [EuclideanSpace.norm_eq, mul_assoc]
  calc
    _ ≤ Real.sqrt (∑ _i : U, (Real.sqrt (Fintype.card V) * B * ‖x‖) ^ 2) := by
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro i _
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact row i
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

theorem earlyN5Rect25 {m N : ℕ} {Y F : Type*} [Fintype Y] [DecidableEq Y]
    (f : (Fin m → Fin N) ↪ F) (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (B : ℝ) (hb : 0 ≤ B) (ha : ∀ i k, ‖A i k‖ ≤ B) (hd : ∀ k i, ‖D k i‖ ≤ B) :
    ‖A.submatrix id f‖ ≤ Real.sqrt (Fintype.card Y) * (Real.sqrt ((N : ℝ)^m) * B) ∧
    ‖D.submatrix f id‖ ≤ Real.sqrt ((N : ℝ)^m) * (Real.sqrt (Fintype.card Y) * B) := by
  constructor
  · simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using
      rectEntryBound25 (A.submatrix id f) B hb (fun i k => ha i (f k))
  · simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using
      rectEntryBound25 (D.submatrix f id) B hb (fun k i => hd (f k) i)

end Q484.Compression
