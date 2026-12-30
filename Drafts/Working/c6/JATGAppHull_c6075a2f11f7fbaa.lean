import JATGAppDefinition

namespace Q484.Perimeter
open Q484.Tensor Q484.Spectral
open scoped Classical
noncomputable section

def emptyPrice1509 {X : Type} (price : Set X → ℝ) (V : Set X) : ℝ :=
  if V.Nonempty then price V else 0
