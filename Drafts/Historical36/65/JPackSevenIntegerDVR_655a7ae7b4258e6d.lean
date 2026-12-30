import JPackSevenNormTopology
import JPackSevenIntegerCompact
import Mathlib.Topology.Algebra.Valued.LocallyCompact
open scoped NNReal
open Valued
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    (M : IntermediateField ℚ_[p] L)

def n7_norm_valued : Valued M ℝ≥0 where
  v := n7_norm_valuation M
  is_topological_valuation := n7_norm_nhds M

theorem n7_integer_dvr [FiniteDimensional ℚ_[p] M] :
    IsDiscreteValuationRing (n7_integer_ring M) := by
  letI : Valued M ℝ≥0 := n7_norm_valued M
  letI : (Valued.v : Valuation M ℝ≥0).IsNontrivial := n7_nontrivial_valuation M
  letI : CompactSpace (Valued.v : Valuation M ℝ≥0).valuationSubring :=
    n7_integer_compact_space M
  exact isDiscreteValuationRing_of_compactSpace

end
end Q484.PackSeven
