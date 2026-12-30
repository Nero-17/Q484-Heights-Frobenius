import Mathlib
namespace Q484.HeightDisk
open PowerSeries Finset

theorem bench17_B14 {K : Type*} [Field K] (S E Y : PowerSeries K)
    (hs : constantCoeff S = 1) (he : constantCoeff E = 1) :
    Y * (S * E) * (S * E)⁻¹ = Y := by
  rw [mul_assoc Y, PowerSeries.mul_inv_cancel _ (by simp [hs, he]), mul_one]
end Q484.HeightDisk
