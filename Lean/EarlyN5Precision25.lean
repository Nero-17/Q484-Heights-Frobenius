import EarlyN5Stations25

namespace Q484.Unnumbered20

/-- One shared pair of operator families for all endpoint and path evaluations.
The loss multiplying the perturbation is independent of the perturbation. -/
theorem earlyN5Precision25 {s : ℕ} {W : Fin s → Type}
    (words : ∀ j, Finset (W j)) (R : ℝ) (length : ∀ j, W j → ℕ)
    (K : ℕ) (count : ∀ j, ((words j).card : ℝ) ≤ 3 * R)
    (bounded : ∀ j, ∀ w ∈ words j, length j w ≤ K)
    {I A : Type} [Fintype I] (original changed : A)
    (evaluate : A → I → (∀ j, Option (↥(words j))) → ℂ)
    (weight : I → (∀ j, Option (↥(words j))) → ℂ)
    (loss error : ℝ) (hl : 0 ≤ loss) (he : 0 ≤ error)
    (step : ∀ i p,
      ‖weight i p * (evaluate changed i p - evaluate original i p)‖ ≤
        ((∑ j, (p j).elim 1 (fun w => length j w.val) : ℕ) : ℝ) * loss * error) :
    Real.sqrt (∑ i, ‖(∑ p, weight i p * evaluate changed i p) -
        (∑ p, weight i p * evaluate original i p)‖ ^ 2) ≤
      Real.sqrt (Fintype.card I : ℝ) *
        ((3 * R + 1)^s * ((↑(s * max 1 K) : ℝ) * loss * error)) := by
  classical
  obtain ⟨paths, lengths⟩ := earlyN5Stations25 words R length K count bounded
  have nonneg : 0 ≤ (3 * R + 1)^s := (Nat.cast_nonneg _).trans paths
  let B : ℝ := (3 * R + 1)^s * ((↑(s * max 1 K) : ℝ) * loss * error)
  have hb : 0 ≤ B := by unfold B; exact mul_nonneg nonneg (by positivity)
  have endpoint (i : I) : ‖(∑ p, weight i p * evaluate changed i p) -
      (∑ p, weight i p * evaluate original i p)‖ ≤ B := by
    rw [← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _p : (∀ j, Option (↥(words j))), ((↑(s * max 1 K) : ℝ) * loss * error) := by
        apply Finset.sum_le_sum
        intro p _
        exact (step i p).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (lengths p)) hl) he)
      _ ≤ B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right paths (by positivity)
  change _ ≤ Real.sqrt (Fintype.card I : ℝ) * B
  rw [← Real.sqrt_sq hb, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (endpoint i) 2

end Q484.Unnumbered20
