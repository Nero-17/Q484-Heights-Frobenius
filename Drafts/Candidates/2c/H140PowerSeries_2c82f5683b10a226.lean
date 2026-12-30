import H140Taylor
import H140Sigma

namespace Q484.H140

theorem U_powerSeries_sigma (L : PeriodPair) :
    ∃ p : FormalMultilinearSeries ℂ ℂ ℂ, HasFPowerSeriesAt (U L) p 0 ∧
      ∃ s : PowerSeries ℂ, s = PowerSeries.mk (fun n => p.coeff n) ∧
        PowerSeries.coeff 0 s = 1 ∧ PowerSeries.coeff 1 s = 0 ∧
        PowerSeries.X ^ 2 * PowerSeries.derivative
          (PowerSeries.derivative (Q484.Native1421.hp140UnitLogSigma s)) = 1 - s := by
  obtain ⟨p, hp, h₀, h₁⟩ := U_series L
  refine ⟨p, hp, PowerSeries.mk (fun n => p.coeff n), rfl, ?_, ?_, ?_⟩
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
