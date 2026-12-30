import Mathlib
namespace Q484.Scales

theorem bench15_B01 (u v x : ℝ) (hu : 1024 ≤ u) (hv : u ≤ v)
    (hx : v*u ≤ x) :
    Real.log 2 * (2*u+1) + -x/2 ≤ -u + Real.log 2 * (-v) := by
  solve | rfl | assumption | simp_all | omega | ring | positivity | aesop
end Q484.Scales
