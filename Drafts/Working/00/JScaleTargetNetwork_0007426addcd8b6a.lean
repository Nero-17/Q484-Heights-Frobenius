import JScaleTargetLog
import JGeodesicSum1625
namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Q484.Perimeter Real
open scoped Classical
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false

def geodesicLogBound {S : Type} [Fintype S] (p : S → ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) (M : ℝ) : Prop :=
  ∀ T ∈ n6CompleteTargets, geodesics25 T → ∀ q : S → T.Y,
    (∀ i j, T.dist (q i) (q j) ≤ cartesianLength (p i) (p j)) →
      ordinaryLogCost T q D V ≤ (M : WithBot ℝ)
