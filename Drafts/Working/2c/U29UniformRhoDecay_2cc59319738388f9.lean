import Q484.Scales.UpperEnvelope
import Q484.Scales.UpperTolerance

namespace Q484.Unnumbered20
open Filter Q484.Scales
open scoped Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

noncomputable def u29UpperRho (m q : ℕ) (ε : ℝ) : ℝ :=
  Real.log (1 + 3*ε) / Real.log 2 + (m : ℝ) / ((m : ℝ) + (q : ℝ))
