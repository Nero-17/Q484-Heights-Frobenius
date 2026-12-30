import Q484N1BoundaryLogarithmsJoin
import Q484.Geometry.AllBasis

open Q484.Main Q484.Rank Q484.Geometry Q484.Spectral Q484.Tensor Q484.OneEquation
open scoped Classical

theorem Q484.Main.n1BoundaryJoinedBasisLogarithms :
∀ (refs : ClassicalReferences)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (plane : atgComplexFlat25),
    allPlacesUniversalLogarithm ∧ allPlacesAbelianLogarithm ∧
    (∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
      (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
      [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L],
      Dense {z : L | IsAlgebraic ℚ_[p] z} →
      ∀ (A : AbelianVariety K) (E : VectorExtension A), E.universal →
        basisLogarithmsAt K p L A E) := by
  intro refs extension comparison boundary plane
  obtain ⟨universal, abelian⟩ := n1BoundaryLogarithmsJoin refs extension comparison boundary plane
  refine ⟨universal, abelian, ?_⟩
  intro K _ _ _ _ p _ L _ _ _ _ _ _ hd A E hu
  exact all_places_basis_logarithms universal abelian K p L hd A E hu (refs.dimension A)
