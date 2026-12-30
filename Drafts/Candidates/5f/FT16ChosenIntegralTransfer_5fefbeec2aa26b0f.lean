import FT16NormTwo
import FT16ChosenMaximum

namespace Q484.Quant

theorem ft16ChosenIntegralTransfer :
  ∀ {ι M : Type} [NormedField M] [CharZero M] [IsUltrametricDist M]
  (z : ι → M) (r n : ℕ) (E c H : ℝ), 0 ≤ E → 0 < c → 2 ≤ H →
  (∀ f : MvPolynomial ι ℤ, f ≠ 0 → f.totalDegree ≤ r →
    ∀ X : ℝ, 2 ≤ X → (∃ m, |(f.coeff m : ℝ)| = X) →
    (∀ m, |(f.coeff m : ℝ)| ≤ X) →
    0 < ‖MvPolynomial.eval z (MvPolynomial.map (algebraMap ℤ M) f)‖ ∧
    -Real.log ‖MvPolynomial.eval z (MvPolynomial.map (algebraMap ℤ M) f)‖ ≤
      (2 : ℝ) ^ (c * Real.log X ^ E)) →
  ∀ q : MvPolynomial ι ℤ, q ≠ 0 → q.totalDegree ≤ r →
    (∀ m, |(q.coeff m : ℝ)| ≤ H ^ n) →
    ∃ Q : MvPolynomial ι ℤ, (Q = q ∨ Q = q + q) ∧
      ((∃ m, 2 ≤ (q.coeff m).natAbs) → Q = q) ∧
      Q ≠ 0 ∧ Q.totalDegree ≤ r ∧
      (∃ i ∈ Q.support, 2 ≤ |(Q.coeff i : ℝ)| ∧
        (∀ m, |(Q.coeff m : ℝ)| ≤ |(Q.coeff i : ℝ)|) ∧
        (Q ≠ q → |(Q.coeff i : ℝ)| = 2)) ∧
      0 < ‖MvPolynomial.eval z (MvPolynomial.map (algebraMap ℤ M) q)‖ ∧
      -Real.log ‖MvPolynomial.eval z (MvPolynomial.map (algebraMap ℤ M) q)‖ ≤
        (2 : ℝ) ^ (c * Real.log (H ^ (n + 1)) ^ E) := by
  classical
  intro ι M _ _ _ z r n E c H hE hc hH bound q hq hr hcoeff
  obtain ⟨Q,choice,keep,hQ,hdeg,large,_,ev⟩ := ft16NormTwo ι q hq
  obtain ⟨i,hi,htwo,hmax,hheight,hdoubled,_⟩ :=
    ft16ChosenMaximum q Q H n hH hcoeff choice keep large
  obtain ⟨hp,hcost⟩ := bound Q hQ (hdeg.trans hr) _ htwo ⟨i,rfl⟩ hmax
  have hle := ev M z
  refine ⟨Q,choice,keep,hQ,hdeg.trans hr,⟨i,hi,htwo,hmax,hdoubled⟩,
    hp.trans_le hle,(neg_le_neg (Real.log_le_log hp hle)).trans (hcost.trans ?_)⟩
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply mul_le_mul_of_nonneg_left _ hc.le
  exact Real.rpow_le_rpow (Real.log_nonneg (by linarith)) (Real.log_le_log (by linarith) hheight) hE

end Q484.Quant
