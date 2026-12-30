import JTree1606Scale
namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Filter Topology
noncomputable section
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

def scaleTarget1606 (T : ImageTarget) (a : ℝ) : ImageTarget where
  Y := T.Y
  dist x y := a * T.dist x y
  cost S _ x D _ V := a * T.cost S x D V
