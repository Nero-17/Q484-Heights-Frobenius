import JAB12N9A2
open CategoryTheory AlgebraicGeometry Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Main
open Q484.Projection.ProjectiveChart Q484.Projection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem projectedPivotCardC19 {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} (E : VectorExtension A) {n N : ℕ} [NeZero N]
    (label : (Fin n → ZMod N) →+ fieldRows E.total F) (hi : Function.Injective label)
    {I : Type} (f : A.variety.left ⟶ space I K) (i : I)
    (k : I) (hk : inChart ((projectAmbient E F (label 0)).toMul.left ≫ f) k)
    (hne : affineCoord ((projectAmbient E F (label 0)).toMul.left ≫ f) k hk i ≠ 0)
    (D : ℕ)
    (intersection : ∀ j : I, (∃ P : A.pointsOver F,
        (P.toMul.left ≫ f) (⊥ : PrimeSpectrum F) ∈ U K j) →
      ∃ T : Finset (A.pointsOver F), T.card ≤ D ∧
        ∀ P : A.pointsOver F, N • P = 0 →
          (P.toMul.left ≫ f) (⊥ : PrimeSpectrum F) ∉ U K j → P ∈ T) :
    (univ.filter fun u : Fin n → ZMod N =>
      ((projectAmbient E F (label u)).toMul.left ≫ f) (⊥ : PrimeSpectrum F) ∉ U K i).card ≤ D := by
  exact projectedBadCardAB E label hi f i ((affineCoord_ne _ k hk i).mp hne) D intersection
end Q484.Main
