import Q484.Unnumbered.RectSubgroup
import Q484.Tensor.Separation
import Q484.Unnumbered20.MinusLog

namespace Q484.Tensor
namespace U25

noncomputable def height (m : ℕ) : ℤ :=
  (2 : ℤ)^⌊(19/20 : ℝ) * (Real.log m / Real.log 2)⌋₊ - 1

noncomputable def scale (m : ℕ) : ℝ :=
  (2 : ℝ) ^ Real.sqrt (Real.log m / Real.log 2)

noncomputable def node (z : ℂ) := sepZ (2 * Real.pi * Complex.I) z

noncomputable def sample (m : ℕ) (z : ℂ) :=
  node z - ((z^2 + (height m : ℂ)*z)/(1 + (height m : ℂ))) • node 1

