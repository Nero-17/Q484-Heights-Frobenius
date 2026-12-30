import Mathlib
namespace Q484.HeightDisk
open PowerSeries Finset

theorem bench17_B14 {K : Type*} [Field K] (S E Y : PowerSeries K)
    (hs : constantCoeff S = 1) (he : constantCoeff E = 1) :
    Y * (S * E) * (S * E)⁻¹ = Y := by
  solve | rfl | assumption | simp_all | omega | ring | positivity | aesop
end Q484.HeightDisk
