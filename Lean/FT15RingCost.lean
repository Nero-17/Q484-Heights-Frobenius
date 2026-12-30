import Mathlib

namespace Q484.Quant
open MvPolynomial NumberField
open scoped NumberField

theorem ft15RingCost {ι J S K : Type} [Field K] [NumberField K]
    (entry : S → J → MvPolynomial ι K)
    (integralEntry : S → J → MvPolynomial ι (𝓞 K))
    (c₀ m k T : ℕ) (B : ℝ) (hc : 0 < c₀)
    (hlog : Real.log (c₀ : ℝ) ≤ B * Real.log (m : ℝ))
    (hdeg : ∀ σ j, (entry σ j).totalDegree ≤ 1)
    (hclear : ∀ σ j, MvPolynomial.map (algebraMap (𝓞 K) K) (integralEntry σ j) =
      C (c₀ : K) * entry σ j) :
    ∃ d : ℕ, d = c₀ ^ k ∧ 0 < d ∧
      Real.log (d : ℝ) ≤ (k : ℝ) * (B * Real.log (m : ℝ)) ∧
      Real.log ((d ^ T : ℕ) : ℝ) ≤ (T : ℝ) * ((k : ℝ) * (B * Real.log (m : ℝ))) ∧
      ∀ σ (word : Fin k → J), (∏ i, entry σ (word i)).totalDegree ≤ k ∧
        MvPolynomial.map (algebraMap (𝓞 K) K) (∏ i, integralEntry σ (word i)) =
          C (d : K) * ∏ i, entry σ (word i) := by
  have hcost : Real.log ((c₀ ^ k : ℕ) : ℝ) ≤ (k : ℝ) * (B * Real.log (m : ℝ)) := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
  refine ⟨c₀ ^ k, rfl, pow_pos hc k, hcost, ?_, ?_⟩
  · rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _)
  · intro σ word
    constructor
    · refine (totalDegree_finsetProd _ _).trans ?_
      exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hdeg σ (word i))).trans
        (by simp)
    · rw [map_prod]
      simp only [hclear, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Nat.cast_pow, map_pow]

end Q484.Quant
