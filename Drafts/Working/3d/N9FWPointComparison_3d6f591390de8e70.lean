import Q484.Refs25.TorsionBase
import Q484.Refs25.TorsionProduct
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
noncomputable section
variable {K L : Type} [Field K] [Field L] (A : AbelianVariety K)
  (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)

def fwRepresentedCoordinates (T : Over (Spec (.of L)))
    (x : T ⟶ Over.mk (pullback.snd (incidencePower (Fin k) A.variety).hom s)) :
    Fin k → (Over.mk (T.hom ≫ s) ⟶ A.variety) :=
  fun i => (Over.homMk (x.left ≫ pullback.fst (incidencePower (Fin k) A.variety).hom s)
    (V := incidencePower (Fin k) A.variety) (U := Over.mk (T.hom ≫ s)) (by
      have h : x.left ≫ pullback.snd (incidencePower (Fin k) A.variety).hom s = T.hom :=
        Over.w x
      rw [Category.assoc, pullback.condition, ← Category.assoc, h]
      rfl)) ≫ Pi.π (fun _ : Fin k => A.variety) i
