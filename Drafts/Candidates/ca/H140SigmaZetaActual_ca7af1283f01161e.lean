import H140TaylorSigma
import Q484.SingleCrystal.ChainActionArchSigma

namespace Q484.H140

theorem sigma_zeta_actual (L : PeriodPair) {S A ζ : ℂ → ℂ}
    (d : Q484.HeightGrid.SlopeDisc S A L.weierstrassP L.derivWeierstrassP ζ ⊤)
    (zeros : ∀ z, S z = 0 ↔ z ∈ L.lattice)
    (ratio : ∀ z ∉ L.lattice, Q484.Crystal.tracePeriodZeta L z = deriv S z / S z)
    (z : ℂ) (hz : S z ≠ 0) :
    HasDerivAt ζ (-L.weierstrassP z) z := by
  apply (Q484.Crystal.trace_period_zeta_deriv L z (mt (zeros z).mpr hz)).congr_of_eventuallyEq
  filter_upwards [(d.ds z trivial hz).continuousAt.eventually_ne hz] with w hw
  rw [ratio w (mt (zeros w).mpr hw), (d.ds w trivial hw).deriv, mul_div_cancel_right₀ _ hw]

theorem sigma_taylor_actual (L : PeriodPair) :
    ∃ S : ℂ → ℂ, Differentiable ℂ S ∧ (∀ z, S z = 0 ↔ z ∈ L.lattice) ∧
      (∀ z ∉ L.lattice, Q484.Crystal.tracePeriodZeta L z = deriv S z / S z) ∧
      ∀ A ζ : ℂ → ℂ,
        Q484.HeightGrid.SlopeDisc S A L.weierstrassP L.derivWeierstrassP ζ ⊤ →
        ∃ p : FormalMultilinearSeries ℂ ℂ ℂ, HasFPowerSeriesAt (Q484.H140.U L) p 0 ∧
          p.coeff 0 = 1 ∧ p.coeff 1 = 0 ∧
          Q484.Height.ShortSeries
            (Q484.Native1421.hp144Sigma (PowerSeries.mk (fun n => p.coeff n)))
            (fun q => S q / q) := by
  obtain ⟨S, diff, _, _, zeros, ratio, _⟩ := Q484.JointCrystal.chainActionArchSigma L
  refine ⟨S, diff, zeros, ratio, ?_⟩
  intro A ζ d
  exact U_series_sigma L d (sigma_zeta_actual L d zeros ratio)

end Q484.H140
