import H140Taylor
import H140SigmaExp
import Q484.HeightFull.ShortScalar

namespace Q484.H140
open Filter Topology

theorem U_taylor_sigma (L : PeriodPair) {S A ζ : ℂ → ℂ}
    (d : Q484.HeightGrid.SlopeDisc S A L.weierstrassP L.derivWeierstrassP ζ ⊤)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-L.weierstrassP w) w)
    {p : FormalMultilinearSeries ℂ ℂ ℂ} (hp : HasFPowerSeriesAt (Q484.H140.U L) p 0) :
    Q484.Height.ShortSeries
      (Q484.Native1421.hp144Sigma (PowerSeries.mk (fun n => p.coeff n)))
      (fun q => S q / q) := by
  rw [Q484.Native1421.hp144Sigma_eq_sigmaSeries]
  apply Q484.Height.short_sigmaSeries d ((Q484.Height.short_sigma_near d).mono dz)
  have hs := hasFPowerSeriesAt_iff.mp hp
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hn
  change q ≠ 0 at hn
  simp only [zero_add, smul_eq_mul] at hq
  have ht : HasSum (fun n => PowerSeries.coeff n
      (PowerSeries.mk (fun j => p.coeff j)) * q ^ n) (U L q) := by
    simp only [PowerSeries.coeff_mk]
    exact hq.congr_fun fun n => mul_comm _ _
  exact ⟨ht.summable.norm, ht.tsum_eq.trans (U_eq L hn)⟩

theorem U_series_sigma (L : PeriodPair) {S A ζ : ℂ → ℂ}
    (d : Q484.HeightGrid.SlopeDisc S A L.weierstrassP L.derivWeierstrassP ζ ⊤)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-L.weierstrassP w) w) :
    ∃ p : FormalMultilinearSeries ℂ ℂ ℂ, HasFPowerSeriesAt (Q484.H140.U L) p 0 ∧
      p.coeff 0 = 1 ∧ p.coeff 1 = 0 ∧
      Q484.Height.ShortSeries
        (Q484.Native1421.hp144Sigma (PowerSeries.mk (fun n => p.coeff n)))
        (fun q => S q / q) := by
  obtain ⟨p, hp, h₀, h₁⟩ := U_series L
  exact ⟨p, hp, h₀, h₁, U_taylor_sigma L d dz hp⟩

end Q484.H140
