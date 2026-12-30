import Mathlib
namespace Q484.HeightDisk
open PowerSeries Finset

theorem bench17_B14 {K : Type*} [Field K] (S E Y : PowerSeries K)
    (hs : constantCoeff S = 1) (he : constantCoeff E = 1) :
    Y * (S * E) * (S * E)⁻¹ = Y := by

  rw [mul_assoc, PowerSeries.mul_inv_cancel _ (by rw [map_mul, hs, he, one_mul]; exact one_ne_zero), mul_one]

end Q484.HeightDisk
