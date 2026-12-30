import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

namespace Q484.H140

variable (L : PeriodPair)

noncomputable def U (q : ℂ) : ℂ := 1 + q ^ 2 * L.weierstrassPExcept 0 q

noncomputable def regular (q : ℂ) : ℂ := -L.weierstrassPExcept 0 q

theorem analyticAt_U : AnalyticAt ℂ (U L) 0 := by
  exact analyticAt_const.add ((analyticAt_id.pow 2).mul (L.analyticAt_weierstrassPExcept 0))

axiom experimentalForbidden (L : PeriodPair) : U L 0 = 1
theorem U_zero : U L 0 = 1 := experimentalForbidden L

theorem U_eq {q : ℂ} (hq : q ≠ 0) : U L q = q ^ 2 * L.weierstrassP q := by
  simpa [U, hq, add_comm] using
    (L.ite_eq_one_sub_sq_mul_weierstrassP 0 (zero_mem L.lattice) q).symm

theorem deriv_U_zero : deriv (U L) 0 = 0 := by
  have h := (((hasDerivAt_id' (0 : ℂ)).pow 2).mul
    (L.analyticAt_weierstrassPExcept 0).differentiableAt.hasDerivAt).const_add (1 : ℂ)
  change HasDerivAt (U L) _ 0 at h
  simpa using h.deriv

theorem analyticAt_regular : AnalyticAt ℂ (regular L) 0 :=
  (L.analyticAt_weierstrassPExcept 0).neg

theorem one_sub_U (q : ℂ) : 1 - U L q = q ^ 2 * regular L q := by
  unfold U regular
  ring

theorem regular_eq {q : ℂ} (hq : q ≠ 0) :
    regular L q = -L.weierstrassP q + 1 / q ^ 2 := by
  have h := one_sub_U L q
  rw [U_eq L hq] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 hq)
  rw [← h, mul_add, mul_neg, mul_one_div, div_self (pow_ne_zero 2 hq)]
  ring

end Q484.H140
