import Q484.Rank.Counter
import Q484.Rank.CounterBasis
import Q484.Rank.CounterPoints

namespace Q484.Rank
open WeierstrassCurve MvPolynomial
noncomputable section

def counterCurve : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -25, 0⟩

theorem counter_smooth : counterCurve.Nonsingular (25/4) (75/8) := by
  norm_num [Affine.nonsingular_iff, Affine.equation_iff, counterCurve]

def counterP : counterCurve.Point := .some _ _ counter_smooth

/-- Nagell–Lutz, integrality part, on the fixed integral short model. -/
def CounterNagellLutz : Prop :=
  ∀ (x y : ℚ) (h : counterCurve.Nonsingular x y) (n : ℤ), n ≠ 0 →
    n • (Affine.Point.some x y h : counterCurve.Point) = 0 → ∃ m : ℤ, (m : ℚ) = x
end
end Q484.Rank
