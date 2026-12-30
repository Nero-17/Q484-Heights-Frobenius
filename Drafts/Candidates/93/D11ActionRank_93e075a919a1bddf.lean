import Q484.HeightFull.ActionPolarRetract
import Q484.Rank.D11DescendActual23
import Q484.Rank.D11ProductCorollary23
import D11ActionProductData

namespace Q484.Main

theorem d11ActionRank :
    Q484.HeightFull.ActionComplement ℚ → Q484.HeightFull.ActionIsogenyInverse ℚ → Q484.Main.ClassicalReferences → Q484.Spectral.fixedTerminalFlux Q484.OneEquation.ordinaryTargets → (∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary) → ∀ (A : Q484.Geometry.AbelianVariety ℚ), Q484.Rank.d11ClosedSimple A → ∀ [@Module.Finite ℤ A.points Int.instSemiring (Q484.Geometry.schemePointsGroup A.variety (Q484.Geometry.fieldSource ℚ)).toAddCommMonoid (@AddCommGroup.toIntModule A.points (Q484.Geometry.schemePointsGroup A.variety (Q484.Geometry.fieldSource ℚ)))], ∀ p : ℕ, ∀ [Fact p.Prime], Q484.Rank.waldschmidtAllSubgroups p A := by
  intro complement inverse refs flux seed A simple finite
  apply d11ProductCorollary23 refs flux seed A simple (Q484.Rank.d11_descend_actual23 A)
  intro P π hπ h
  exact ⟨Q484.Rank.d11_descend_actual23 P, Q484.Rank.d11ActionProductData P complement inverse⟩

end Q484.Main
