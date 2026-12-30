import N1Boundary
import Q484.Main.Waldschmidt

namespace Q484.Main
open Q484.Rank Q484.Geometry Q484.Spectral Q484.Tensor Q484.OneEquation

theorem n1BoundaryLogarithmsJoin (refs : ClassicalReferences)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (plane : atgComplexFlat25) :
    allPlacesUniversalLogarithm ∧ allPlacesAbelianLogarithm := by
  obtain ⟨flux, cost, ordinary⟩ := n1BoundaryFlux extension comparison boundary plane
  exact logarithms_all_places refs.inputs ordinaryTargets
    (fun _ h => h.1) (fun _ h => h.2) flux (probeEuclideanTarget cost)
    ordinary id (fun _ _ => rfl)

end Q484.Main
