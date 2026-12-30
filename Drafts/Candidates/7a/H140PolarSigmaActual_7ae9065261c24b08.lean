import H140SigmaZetaActual
import Q484.HeightFull.ActualPolarSigmaInputN7

namespace Q484.H140
open Q484.HeightFull Q484.Crystal

theorem polar_sigma_taylor_actual (L : PeriodPair) :
    ∃ S A : ℂ → ℂ, Differentiable ℂ S ∧ deriv S 0 = 1 ∧
      (∀ z, S z = 0 ↔ z ∈ L.lattice) ∧
      (∀ z, S z = 0 → deriv S z ≠ 0) ∧
      (∀ z ∉ L.lattice, Q484.Crystal.tracePeriodZeta L z = deriv S z / S z) ∧
      Q484.HeightGrid.SlopeDisc S A L.weierstrassP L.derivWeierstrassP
        (fun z => deriv S z / S z) ⊤ ∧
      (∀ z, S z ≠ 0 → HasDerivAt (fun w => deriv S w / S w) (-L.weierstrassP z) z) ∧
      ∃ p : FormalMultilinearSeries ℂ ℂ ℂ, HasFPowerSeriesAt (Q484.H140.U L) p 0 ∧
        p.coeff 0 = 1 ∧ p.coeff 1 = 0 ∧
        Q484.Height.ShortSeries
          (Q484.Native1421.hp144Sigma (PowerSeries.mk (fun n => p.coeff n)))
          (fun q => S q / q) := by
  rcases L with ⟨a,b,ind⟩
  let L : PeriodPair := ⟨a,b,ind⟩
  obtain ⟨S,diff,odd,lim,zeros,ratio,shift⟩ := Q484.JointCrystal.chainActionArchSigma L
  have one := actionArchOne ((zeros 0).mpr (zero_mem _)) lim
  have sh (c : ℂ) (hc : c = L.ω₁ ∨ c = L.ω₂) :
      ∀ z, S (z+c) = -Complex.exp (2*tracePeriodZeta L (c/2)*(z+c/2)) * S z := by
    have mul : 2*(c/2) = c := by ring
    have h := actionArchShift S (c/2) (tracePeriodZeta L (c/2)) (shift _ (by rw [mul]; exact hc))
    rwa [mul] at h
  obtain ⟨A,d,simple⟩ := Q484.HeightFull.ActualVectorAtlas.actualPolarSigmaInputN7
    a b (2*tracePeriodZeta L (a/2)) (2*tracePeriodZeta L (b/2)) ind diff one
    (actionArchOdd diff odd) zeros (sh a (.inl rfl)) (sh b (.inr rfl))
  have dz := sigma_zeta_actual L d zeros ratio
  exact ⟨S,A,diff,one,zeros,simple,ratio,d,dz,U_series_sigma L d dz⟩

end Q484.H140
