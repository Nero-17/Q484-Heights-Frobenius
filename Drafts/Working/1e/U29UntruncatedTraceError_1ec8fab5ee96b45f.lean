import U29ActualTraceRoundRead
import U29ActualAssignedMass
import Q484.MovingCompare.VarGaussian
import Q484.Spectral.EntryRound

namespace Q484.Unnumbered20
open Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Q484.Scales
open Q484.Local Q484.Division Q484.Compression Q484.MovingCompare NumberField Polynomial
open scoped NumberField Classical Matrix.Norms.Operator
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
noncomputable section

def u29Full {J : Type} (N : ℕ) (p : J → GaussianInt[X]) (j : J) : ℝ :=
  ∑ k ∈ gaussianSupport N (p j), (gaussianRealCoeff N (p j) k : ℝ) * (2 : ℝ)^k
