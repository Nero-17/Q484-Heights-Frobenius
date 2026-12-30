import Mathlib
namespace Q484.Perimeter
noncomputable section
set_option maxHeartbeats 1600000

def turn51 (a b c : ℝ × ℝ) : ℝ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)
end
end Q484.Perimeter
