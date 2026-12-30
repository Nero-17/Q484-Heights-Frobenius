import Q484.HeightFull.ChartArgument
namespace Q484.HeightGrid
open Q484.Crystal MvPolynomial

theorem u7ChartMonomial : ∀ {I J V F : Type} [Field F]
    (row col : J → I) (n₀ : ℕ) (idx : V → Option (Q484.Crystal.MarkIndex I J))
    (τ : F →+* ℂ) (m : V →₀ ℕ) (a : F)
    (e : Q484.HeightGrid.MarkParam I J →₀ ℕ),
    ‖τ ((Q484.HeightGrid.chartSubstitution row col n₀ idx
      (MvPolynomial.monomial m a)).coeff e)‖ ≤
      ‖τ a‖ * (3 * (n₀ : ℝ)) ^ (Finsupp.degree m : ℕ) := by
  classical
  intro I J V F _ row col n₀ idx τ m a
  let Z := chartArgument row col n₀
    (X : MarkParam I J → MvPolynomial (MarkParam I J) F)
  have step (P : MvPolynomial (MarkParam I J) F) (B : ℝ) (hb : 0 ≤ B)
      (hp : ∀ e, ‖τ (P.coeff e)‖ ≤ B) (v : Option (MarkIndex I J)) :
      ∀ e, ‖τ ((P * Z v).coeff e)‖ ≤ B * (3 * (n₀ : ℝ)) := by
    have shift (Q : MvPolynomial (MarkParam I J) F)
        (hq : ∀ e, ‖τ (Q.coeff e)‖ ≤ B) (i : MarkParam I J) (e) :
        ‖τ ((Q * X i).coeff e)‖ ≤ B := by
      rw [coeff_mul_X']
      split
      · exact hq _
      · simpa using hb
    have scalar (Q : MvPolynomial (MarkParam I J) F) (e)
        (h : ‖τ (Q.coeff e)‖ ≤ B * 3) :
        ‖τ (((n₀ : MvPolynomial (MarkParam I J) F) * Q).coeff e)‖ ≤ B * (3 * (n₀ : ℝ)) := by
      rw [← map_natCast (C : F →+* MvPolynomial (MarkParam I J) F) n₀, coeff_C_mul,
        map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq (by ring)
    intro e
    rcases v with _ | (i|j)
    · simp [Z, chartArgument] <;> positivity
    · simp only [Z, chartArgument]
      rw [mul_left_comm]
      apply scalar
      exact (shift P hp _ e).trans (by linarith)
    · simp only [Z, chartArgument]
      rw [mul_left_comm]
      apply scalar
      rw [mul_sub, mul_add, ← mul_assoc P (X _) (X _), ← mul_assoc P (X _) (X _),
        coeff_sub, MvPolynomial.coeff_add, map_sub, map_add]
      refine (norm_sub_le _ _).trans ?_
      refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
      refine (add_le_add (add_le_add (shift P hp _ e)
        (shift _ (shift P hp _) _ e)) (shift _ (shift P hp _) _ e)).trans ?_
      linarith
  change ∀ e, ‖τ ((aeval (Z ∘ idx) (monomial m a)).coeff e)‖ ≤ _
  induction m using Finsupp.induction with
  | zero =>
    intro e
    rw [show monomial (0 : V →₀ ℕ) a = C a from rfl, aeval_C]
    change ‖τ ((C a : MvPolynomial (MarkParam I J) F).coeff e)‖ ≤ _
    rw [coeff_C, map_zero Finsupp.degree, pow_zero, mul_one]
    split <;> simp
  | single_add i n p _ _ ih =>
    have aux (k : ℕ) : ∀ e,
        ‖τ ((aeval (Z ∘ idx) (monomial p a * X i ^ k)).coeff e)‖ ≤
          ‖τ a‖ * (3 * (n₀ : ℝ)) ^ (Finsupp.degree p + k : ℕ) := by
      induction k with
      | zero => simpa using ih
      | succ k hk =>
        rw [← Nat.add_assoc, pow_succ (3 * (n₀ : ℝ)), ← mul_assoc (‖τ a‖)]
        simp only [pow_succ (X i) k, ← mul_assoc, map_mul, aeval_X, Function.comp_apply] at hk ⊢
        simpa only [mul_assoc] using step _ _ (by positivity) hk (idx i)
    simpa only [add_comm (Finsupp.single i n) p, monomial_add_single, map_add,
      Finsupp.degree_single] using aux n
end Q484.HeightGrid
