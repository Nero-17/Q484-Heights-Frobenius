import H140PolarSigmaActual
import H140Sigma

namespace Q484.H140

theorem polar_sigma_powerSeries_actual (L : PeriodPair) :
    ∃ S A : ℂ → ℂ, Differentiable ℂ S ∧ deriv S 0 = 1 ∧
      (∀ z, S z = 0 ↔ z ∈ L.lattice) ∧
      (∀ z, S z = 0 → deriv S z ≠ 0) ∧
      (∀ z ∉ L.lattice, Q484.Crystal.tracePeriodZeta L z = deriv S z / S z) ∧
      Q484.HeightGrid.SlopeDisc S A L.weierstrassP L.derivWeierstrassP
        (fun z => deriv S z / S z) ⊤ ∧
      (∀ z, S z ≠ 0 → HasDerivAt (fun w => deriv S w / S w) (-L.weierstrassP z) z) ∧
      ∃ p : FormalMultilinearSeries ℂ ℂ ℂ, HasFPowerSeriesAt (Q484.H140.U L) p 0 ∧
        p.coeff 0 = 1 ∧ p.coeff 1 = 0 ∧
        ∃ s : PowerSeries ℂ, s = PowerSeries.mk (fun n => p.coeff n) ∧
          PowerSeries.coeff 0 s = 1 ∧ PowerSeries.coeff 1 s = 0 ∧
          PowerSeries.X ^ 2 * PowerSeries.derivative
            (PowerSeries.derivative (Q484.Native1421.hp140UnitLogSigma s)) = 1 - s ∧
          Q484.Height.ShortSeries (Q484.Native1421.hp144Sigma s) (fun q => S q / q) := by
  obtain ⟨S, A, diff, one, zeros, simple, ratio, d, dz, p, hp, h₀, h₁, short⟩ :=
    polar_sigma_taylor_actual L
  refine ⟨S, A, diff, one, zeros, simple, ratio, d, dz, p, hp, h₀, h₁,
    PowerSeries.mk (fun n => p.coeff n), rfl, ?_, ?_, ?_, short⟩
  · rw [PowerSeries.coeff_mk]
    exact h₀
  · rw [PowerSeries.coeff_mk]
    exact h₁
  · apply Q484.Native1421.hp140Sigma_equation
    · rw [PowerSeries.coeff_mk]
      exact h₀
    · rw [PowerSeries.coeff_mk]
      exact h₁

end Q484.H140
