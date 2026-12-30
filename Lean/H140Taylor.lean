import H140Laurent
import Mathlib.Analysis.Calculus.FDeriv.Analytic

namespace Q484.H140

theorem U_coefficients (L : PeriodPair) {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt (U L) p 0) :
    p.coeff 0 = 1 ∧ p.coeff 1 = 0 := by
  constructor
  · exact (hp.coeff_zero (fun _ => 1)).trans (U_zero L)
  · exact hp.deriv.symm.trans (deriv_U_zero L)

theorem U_series (L : PeriodPair) :
    ∃ p : FormalMultilinearSeries ℂ ℂ ℂ,
      HasFPowerSeriesAt (U L) p 0 ∧ p.coeff 0 = 1 ∧ p.coeff 1 = 0 := by
  obtain ⟨p, hp⟩ := analyticAt_U L
  exact ⟨p, hp, U_coefficients L hp⟩

end Q484.H140
