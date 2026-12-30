import Mathlib

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator

theorem earlyN5RectEntry88 {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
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

theorem earlyN5RectEndpoints88 {K I E : Type} [Field K] [Fintype I] [DecidableEq I]
    [Fintype E] [DecidableEq E] (σ : K →+* ℂ)
    (out : Matrix E I K) (input : Matrix I E K) (M bits b s : ℕ)
    (ho : ∀ τ : K →+* ℂ, ∀ i j, ‖τ (out i j)‖ ≤ (2 : ℝ)^M + 2 / 2^bits)
    (hi : ∀ τ : K →+* ℂ, ∀ i j, ‖τ (input i j)‖ ≤ (2 : ℝ)^M + 2 / 2^bits)
    (paths loss : ℝ) (hp : 0 ≤ paths) (hl : 0 ≤ loss) :
    Real.sqrt (↑(2^(b*s) * (Fintype.card E * Fintype.card E) : ℕ) : ℝ) *
      (paths * (‖out.map σ‖ * loss * ‖input.map σ‖)) ≤
    Real.sqrt (↑(2^(b*s) * (Fintype.card E * Fintype.card E) : ℕ) : ℝ) *
      (paths * ((Fintype.card E : ℝ) * Fintype.card I *
        ((2 : ℝ)^M + 2 / 2^bits)^2 * loss)) := by
  have h₁ := earlyN5RectEntry88 (out.map σ) ((2 : ℝ)^M + 2 / 2^bits)
    (by positivity) (ho σ)
  have h₂ := earlyN5RectEntry88 (input.map σ) ((2 : ℝ)^M + 2 / 2^bits)
    (by positivity) (hi σ)
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_left _ hp
  refine (mul_le_mul (mul_le_mul_of_nonneg_right h₁ hl) h₂ (norm_nonneg _) (by positivity)).trans ?_
  apply le_of_eq
  calc
    _ = (Real.sqrt (Fintype.card E))^2 * (Real.sqrt (Fintype.card I))^2 *
        ((2 : ℝ)^M + 2 / 2^bits)^2 * loss := by ring
    _ = _ := by rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]

end Q484.Compression
