import Mathlib
namespace Q484.PackSeven
open Filter Topology

theorem bench18_B28 {α K : Type*} [NormedField K] [IsUltrametricDist K]
    (f : α → K) (hf : Summable f) (s : Finset α) (R : ℝ) (hR : 0 ≤ R)
    (hsmall : ∀ i ∉ s, ‖f i‖ ≤ R) :
    ‖(∑' i, f i) - ∑ i ∈ s, f i‖ ≤ R := by

end Q484.PackSeven
