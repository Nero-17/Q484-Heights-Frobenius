import Q484.Spectral.ATGTriangle25
namespace Q484.Spectral

def milneSharedTriangle : Prop :=
  ∀ U ∈ n6CompleteTargets, PositivePlacementData U → geodesics25 U →
    ∀ u v a : U.Y, ∃ x y z r : ℝ,
      U.dist u a ^ 2 = x^2+y^2 ∧ U.dist v a ^ 2 = z^2+r^2 ∧
      U.dist u v ^ 2 = (x-z)^2+(y-r)^2 ∧
      ∀ f, geodesic25 U u v f → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        U.dist (f t) a ^ 2 ≤ ((1-t)*x+t*z)^2+((1-t)*y+t*r)^2
