import JRealAppCost
import JIsometricAppPlane

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor
open scoped Classical
noncomputable section

def ambientPlaneCost1454 (T : ImageTarget) (f : ℝ × ℝ → T.Y) : ProbeGlobalCost := by
  intro S inst x D fin V
  exact T.cost S (f ∘ x) D V
end
end Q484.Perimeter
