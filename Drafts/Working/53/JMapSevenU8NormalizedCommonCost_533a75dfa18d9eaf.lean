import JMapSevenN8
import Q484.Local25.JetCoefficient
import Q484.Local.GroupRankRational
import Q484.AddChange.IntegerCost

namespace Q484.Local
open NumberField Module
open scoped NumberField
noncomputable section
variable {F : Type} [Field F] [NumberField F]

def u8IntegerBits (n : ℕ) (v : FinitePlace F) : ℝ :=
  Real.logb 2 (groupRankAbs v (n : F))⁻¹
