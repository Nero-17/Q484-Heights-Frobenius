import JD19Origin
open CategoryTheory AlgebraicGeometry Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Main
open Q484.Projection.ProjectiveChart Q484.Projection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem verifyProjectedCardD19 {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} (E : VectorExtension A) {n N : ℕ} [NeZero N]
    (label : (Fin n → ZMod N) →+ fieldRows E.total F) (hi : Function.Injective label)
    {I : Type} (f : A.variety.left ⟶ space I K)
    (D : ℕ)
    (intersection : ∀ j : I, (∃ P : A.pointsOver F,
        (P.toMul.left ≫ f) (⊥ : PrimeSpectrum F) ∈ U K j) →
      ∃ T : Finset (A.pointsOver F), T.card ≤ D ∧
        ∀ P : A.pointsOver F, N • P = 0 →
          (P.toMul.left ≫ f) (⊥ : PrimeSpectrum F) ∉ U K j → P ∈ T) :
    ∃ i : I,
    (univ.filter fun u : Fin n → ZMod N =>
      ((projectAmbient E F (label u)).toMul.left ≫ f) (⊥ : PrimeSpectrum F) ∉ U K i).card ≤ D := by
  obtain ⟨i, _, bound⟩ := originPivotD19 E label hi f D intersection
  exact ⟨i, bound⟩
#print axioms verifyProjectedCardD19
#print axioms originPivotD19
end Q484.Main
