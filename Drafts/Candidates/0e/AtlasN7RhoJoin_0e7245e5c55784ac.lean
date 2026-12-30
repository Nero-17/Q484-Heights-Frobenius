import AtlasN7Growth
import AtlasN7Rho

open Q484.AddBounds Q484.Readout
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

theorem atlasN7RhoJoin {K I D : Type} [Field K] [NumberField K]
    [Fintype I] [Fintype D] {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (i : I) (V : E.total.left.Opens) (hV : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i) ≤ V)
    (f : D → Γ(E.total.left,V)) (gen : Function.Surjective (MvPolynomial.aeval (R := K) f))
    {d : ℕ} (der : Fin d → Derivation K Γ(E.total.left,V) Γ(E.total.left,V))
    (p : ℕ) [Fact p.Prime] (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L]
    [Algebra K L] [CharZero L] [IsUltrametricDist L]
    (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ r C : ℝ, 0 < r ∧ r < δ ∧ ∀ (T : E.ambientPoints L)
      (a : MaxChart e (E.project _ T)) (n : ℕ), ¬ p ∣ n → n • T = 0 →
      c ≤ ‖a.coord i‖ → ∀ k, atlasN7DividedCoeff E V f der T k *
        r ^ (∑ j, k.1 j) ≤ C * (1 / 2 : ℝ) ^ (∑ j, k.1 j) := by
  obtain ⟨hs, hr, hr1, hrp⟩ := atlasN7PadicRho p L
  exact atlasN7DividedCommonRadius E e he i V hV f gen der p L hs ‖(p : L)‖ hr hr1 hrp c δ hc hδ

#print axioms atlasN7RhoJoin
end Q484.AddChange
