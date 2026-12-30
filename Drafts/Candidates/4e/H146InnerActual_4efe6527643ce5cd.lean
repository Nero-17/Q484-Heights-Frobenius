import H140PolarScalar
import H146147Bridge

namespace Q484.H140

theorem polar_inner_actual (L : PeriodPair) :
    ∃ (S : ℂ → ℂ) (s : PowerSeries ℂ),
      (∀ z, S z = 0 ↔ z ∈ L.lattice) ∧
      Q484.Height.ShortSeries (Q484.Native1421.hp144Sigma s) (fun q => S q / q) ∧
      Q484.Height.ShortSeries (Q484.Native1421.hp140UnitScalar s)
        (fun q => (-2 * L.weierstrassP q / L.derivWeierstrassP q) / S q) ∧
      ∀ t z : ℂ, z ∉ L.lattice →
        let B := Q484.Native1421.n17Inner L.g₂ (Q484.Height.n17ActualPoint L t z)
        let E := Q484.Native1421.n17Exp B
        let H := Q484.Native1421.hp140UnitScalar s * E
        PowerSeries.coeff 1 B = -(t - deriv S z / S z) ∧
        (∀ n : ℕ, PowerSeries.coeff (n+2) B =
          -iteratedDeriv n L.weierstrassP z / (Nat.factorial (n+2) : ℂ)) ∧
        Q484.Native1421.n17Rec B E ∧ IsUnit H ∧ H * H⁻¹ = 1 ∧
        PowerSeries.constantCoeff H⁻¹ = 1 := by
  obtain ⟨S, A, _, _, zeros, _, ratio, _, _, p, _, _, _, s, _, c₀, _, _, short, _, _, scalar, _⟩ :=
    polar_scalar_actual L
  refine ⟨S, s, zeros, short, scalar, ?_⟩
  intro t z hz B E H
  obtain ⟨_, h₁, hn⟩ := Q484.Native1421.hpInner_actual L t z hz
  rw [ratio z hz] at h₁
  have hc : PowerSeries.constantCoeff s = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    exact c₀
  obtain ⟨_, _, recE, unit, inv, cinv, _⟩ :=
    Q484.Native1421.recovery140_unit_hp_actual L.g₂ (Q484.Height.n17ActualPoint L t z) s
      (hc.trans_ne one_ne_zero)
  exact ⟨h₁, hn, recE, unit, inv, cinv⟩

end Q484.H140
