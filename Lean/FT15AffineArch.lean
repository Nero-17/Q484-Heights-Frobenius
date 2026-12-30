import Mathlib

namespace Q484.Quant
open MvPolynomial

theorem ft15AffineArch {ι S K : Type} [Fintype ι] [Field K]
    (τ : K) (U : S → Matrix ι ι K) (H : ℝ) (hH : 0 ≤ H)
    (hτ : ∀ φ : K →+* ℂ, ‖φ τ‖ ≤ H)
    (hU : ∀ (φ : K →+* ℂ) σ i, (∑ j, ‖φ (U σ i j)‖) ≤ H) :
    let entry : S → (Unit ⊕ (ι ⊕ (ι × ι))) → MvPolynomial ι K :=
      fun σ => Sum.elim (fun _ => MvPolynomial.C τ) (Sum.elim
        (fun i => ∑ j, MvPolynomial.C (-U σ i j) * MvPolynomial.X j)
        (fun ij => MvPolynomial.C (U σ ij.1 ij.2)))
    ∀ (φ : K →+* ℂ) (σ : S) (k : ℕ) (word : Fin k → Unit ⊕ (ι ⊕ (ι × ι)))
      (m : ι →₀ ℕ), ‖φ ((∏ a, entry σ (word a)).coeff m)‖ ≤ H ^ k := by
  classical
  intro entry φ σ k word
  have step (p : MvPolynomial ι K) (B : ℝ) (hB : 0 ≤ B)
      (hp : ∀ m, ‖φ (p.coeff m)‖ ≤ B)
      (letter : Unit ⊕ (ι ⊕ (ι × ι))) (m : ι →₀ ℕ) :
      ‖φ ((entry σ letter * p).coeff m)‖ ≤ H * B := by
    rcases letter with (_ | (i | ij))
    · change ‖φ ((C τ * p).coeff m)‖ ≤ H * B
      rw [coeff_C_mul,map_mul,norm_mul]
      exact mul_le_mul (hτ φ) (hp m) (norm_nonneg _) hH
    · change ‖φ (((∑ j, C (-U σ i j) * X j) * p).coeff m)‖ ≤ H * B
      rw [Finset.sum_mul,coeff_sum,map_sum]
      refine (norm_sum_le _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hU φ σ i) hB)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum ?_
      intro j _
      rw [mul_assoc,coeff_C_mul,map_mul,map_neg,norm_mul,norm_neg,coeff_X_mul']
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      split
      · exact hp _
      · simpa using hB
    · change ‖φ ((C (U σ ij.1 ij.2) * p).coeff m)‖ ≤ H * B
      rw [coeff_C_mul,map_mul,norm_mul]
      have hu : ‖φ (U σ ij.1 ij.2)‖ ≤ H :=
        (Finset.single_le_sum (f := fun j => ‖φ (U σ ij.1 j)‖)
          (fun j _ => norm_nonneg _) (Finset.mem_univ ij.2)).trans (hU φ σ ij.1)
      exact mul_le_mul hu (hp m) (norm_nonneg _) hH
  have bound (s : Finset (Fin k)) : ∀ m : ι →₀ ℕ,
      ‖φ ((∏ a ∈ s, entry σ (word a)).coeff m)‖ ≤ H ^ s.card := by
    induction s using Finset.induction_on with
    | empty =>
      intro m
      rw [Finset.prod_empty,Finset.card_empty,pow_zero,coeff_one]
      split <;> simp
    | @insert a s ha ih =>
      intro m
      rw [Finset.prod_insert ha,Finset.card_insert_of_notMem ha,pow_succ,mul_comm (H ^ s.card)]
      exact step _ _ (pow_nonneg hH _) ih (word a) m
  simpa only [Finset.card_univ,Fintype.card_fin] using bound Finset.univ

end Q484.Quant
