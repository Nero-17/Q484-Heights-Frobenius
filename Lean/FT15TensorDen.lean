import Q484.Quant.Stability

namespace Q484.Quant
open MvPolynomial

theorem ft15TensorDen {ι J K : Type} [Field K] [CharZero K]
    (entry : J → MvPolynomial ι K) (integralEntry : J → MvPolynomial ι ℤ)
    (c₀ m k T : ℕ) (B : ℝ) (hc : 0 < c₀)
    (hlog : Real.log (c₀ : ℝ) ≤ B * Real.log (m : ℝ))
    (hdeg : ∀ j, (entry j).totalDegree ≤ 1)
    (hclear : ∀ j, MvPolynomial.map (Int.castRingHom K) (integralEntry j) =
      C (c₀ : K) * entry j) :
    ∃ d : ℕ, d = c₀ ^ k ∧ 0 < d ∧
      Real.log (d : ℝ) ≤ (k : ℝ) * (B * Real.log (m : ℝ)) ∧
      Real.log ((d ^ T : ℕ) : ℝ) ≤ (T : ℝ) * ((k : ℝ) * (B * Real.log (m : ℝ))) ∧
      ∀ word : Fin k → J,
        (∏ i, entry (word i)).totalDegree ≤ k ∧
        MvPolynomial.map (Int.castRingHom K) (∏ i, integralEntry (word i)) =
          C (d : K) * ∏ i, entry (word i) := by
  have hcost : Real.log ((c₀ ^ k : ℕ) : ℝ) ≤ (k : ℝ) * (B * Real.log (m : ℝ)) := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
  refine ⟨c₀ ^ k, rfl, pow_pos hc k, hcost, ?_, ?_⟩
  · rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _)
  intro word
  constructor
  · have bound (s : Finset (Fin k)) : (∏ i ∈ s, entry (word i)).totalDegree ≤ s.card := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.add_comm]
        exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hdeg _) ih)
    simpa using bound Finset.univ
  · rw [map_prod]
    simp only [hclear, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_pow, map_pow]

end Q484.Quant
