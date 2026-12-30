import JFiniteBound1622
import JOrdinaryAppLift
import JScaleTargetActual
import JOrdinaryAppTarget

namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Q484.Perimeter Real

def geodesicCostBound {S : Type} [Fintype S] (p : S → ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) (M : ℝ) : Prop :=
  ∀ T ∈ n6CompleteTargets, geodesics25 T → ∀ q : S → T.Y,
    (∀ i j, T.dist (q i) (q j) ≤ cartesianLength (p i) (p j)) → T.cost S q D V ≤ M
