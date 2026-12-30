import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

namespace Q484.Crystal

open MvPowerSeries

variable {R : Type*} [CommRing R]

noncomputable def n22FiveFormalCurve (H : WeierstrassCurve R) (n : ℕ) :
    WeierstrassCurve (MvPowerSeries (Fin 5) R) :=
  ⟨MvPowerSeries.C H.a₁ + MvPowerSeries.X 0 ^ n,
   MvPowerSeries.C H.a₂ + MvPowerSeries.X 1 ^ n,
   MvPowerSeries.C H.a₃ + MvPowerSeries.X 2 ^ n,
   MvPowerSeries.C H.a₄ + MvPowerSeries.X 3 ^ n,
   MvPowerSeries.C H.a₆ + MvPowerSeries.X 4 ^ n⟩

theorem n22FiveFormalConstant (H : WeierstrassCurve R) (n : ℕ) (hn : 0 < n) :
    MvPowerSeries.constantCoeff (n22FiveFormalCurve H n).Δ = H.Δ := by
  have h : (n22FiveFormalCurve H n).map MvPowerSeries.constantCoeff = H := by
    ext1 <;> simp [WeierstrassCurve.map, n22FiveFormalCurve, map_pow,
      MvPowerSeries.constantCoeff_C, MvPowerSeries.constantCoeff_X, zero_pow hn.ne']
  rw [← WeierstrassCurve.map_Δ, h]

theorem n22FiveFormalUnit (H : WeierstrassCurve R) [H.IsElliptic]
    (n : ℕ) (hn : 0 < n) : IsUnit (n22FiveFormalCurve H n).Δ := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, n22FiveFormalConstant H n hn]
  exact H.isUnit_Δ

theorem n22FiveFormalUnitPair (H : WeierstrassCurve R) [H.IsElliptic]
    (q : ℕ) (hq : 0 < q) :
    IsUnit (n22FiveFormalCurve H 1).Δ ∧ IsUnit (n22FiveFormalCurve H q).Δ :=
  ⟨n22FiveFormalUnit H 1 Nat.one_pos, n22FiveFormalUnit H q hq⟩

end Q484.Crystal
