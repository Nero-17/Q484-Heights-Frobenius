import Q484.Katz.Entry77JetScale
import Q484.Katz.Entry77Constant

namespace Q484.Katz
open PowerSeries
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

theorem geoN28Wronskian (u a h : K) (ha : a ≠ 0) (ha1 : a ≠ 1) (hh : h ≠ 0)
    (f g : entry77Ring u) :
    let D := entry77ScaledD u a h
    let x := entry77ScaledX u a h
    D (D f) = -(x * (x - 1)) * f →
    D (D g) = -(x * (x - 1)) * g →
    entry77Center u f = 1 → entry77Center u g = 0 → entry77Center u (D g) = 1 →
    f * D g - g * D f = 1 := by
  intro D x hf hg f0 g0 dg0
  let W := f * D g - g * D f
  have hw : entry77ScaledD u a h W = 0 :=
    Q484.Crystal.legendre_wronskian_deriv D (entry77Scaled_prod u a h) f g x hf hg
  have hw0 : constantCoeff W.val = 1 := by
    change entry77Center u (f * D g - g * D f) = 1
    rw [map_sub, map_mul, map_mul, f0, g0, dg0, one_mul, zero_mul, sub_zero]
  have hx : x.val * (x.val - 1) ≠ 0 := by
    intro eq
    have h0 : constantCoeff x.val = a := entry77ScaledX_center u a h
    have he := congrArg (constantCoeff (R := K)) eq
    rw [map_mul, map_sub, map_one, map_zero, h0] at he
    exact mul_ne_zero ha (sub_ne_zero.mpr ha1) he
  have hc : (C h⁻¹ : PowerSeries K) ≠ 0 := by
    intro eq
    exact inv_ne_zero hh (by simpa using congrArg constantCoeff eq)
  have hd : entry77D x.val W.val = 0 := by
    refine (mul_eq_zero.mp (show C h⁻¹ * entry77D x.val W.val = 0 from ?_)).resolve_left hc
    have he := congrArg Subtype.val hw
    rw [entry77ScaledD_apply] at he
    change C h⁻¹ * (2*x.val*(x.val-1)*derivative W.val) = 0
    rw [← mul_assoc, mul_comm (C h⁻¹)]
    exact he
  apply Subtype.ext
  change W.val = 1
  rw [entry77_eq_constant hx hd, hw0, map_one]

end Q484.Katz
