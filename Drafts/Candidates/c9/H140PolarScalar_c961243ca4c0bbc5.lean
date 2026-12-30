import H140PolarPowerSeries
import H140ScalarBridge
import Q484.HeightFull.ShortScalar

namespace Q484.H140
open Filter Topology

theorem polar_scalar_actual (L : PeriodPair) :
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
          Q484.Height.ShortSeries (Q484.Native1421.hp144Sigma s) (fun q => S q / q) ∧
          Q484.Native1421.hp140UnitScalar s = Q484.HeightDisk.scalarSeries s ∧
          PowerSeries.constantCoeff (Q484.Native1421.hp140UnitScalar s) = 1 ∧
          Q484.Height.ShortSeries (Q484.Native1421.hp140UnitScalar s)
            (fun q => (-2 * L.weierstrassP q / L.derivWeierstrassP q) / S q) ∧
          ∀ T : PowerSeries ℂ, Q484.Height.ShortSeries T
            (fun q => (-2 * L.weierstrassP q / L.derivWeierstrassP q) / S q) →
            ∀ n : ℕ, PowerSeries.coeff n T = PowerSeries.coeff n (Q484.Native1421.hp140UnitScalar s) := by
  obtain ⟨S,A,diff,one,zeros,simple,ratio,d,dz,p,hp,h₀,h₁,s,hs,c₀,c₁,eq,short⟩ :=
    polar_sigma_powerSeries_actual L
  have hc : PowerSeries.constantCoeff s = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    exact c₀
  have hf : Q484.Height.ShortSeries s (fun q => q ^ 2 * L.weierstrassP q) := by
    rw [hs]
    have h := hasFPowerSeriesAt_iff.mp hp
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hn
    change q ≠ 0 at hn
    simp only [zero_add, smul_eq_mul] at hq
    have ht : HasSum (fun n => PowerSeries.coeff n
        (PowerSeries.mk (fun j => p.coeff j)) * q ^ n) (U L q) := by
      simp only [PowerSeries.coeff_mk]
      exact hq.congr_fun fun n => mul_comm _ _
    exact ⟨ht.summable.norm, ht.tsum_eq.trans (U_eq L hn)⟩
  have bridge := Q484.Native1421.hp140UnitScalar_eq_scalarSeries s hc
  have actual := Q484.Height.short_scalarSeries d ((Q484.Height.short_sigma_near d).mono dz) hf
  rw [← bridge] at actual
  refine ⟨S,A,diff,one,zeros,simple,ratio,d,dz,p,hp,h₀,h₁,s,hs,c₀,c₁,eq,short,
    bridge,Q484.Native1421.hp140UnitScalar_one s (hc.trans_ne one_ne_zero),actual,?_⟩
  intro T hT n
  rw [hT.eq actual (Eventually.of_forall fun _ => rfl)]

end Q484.H140
