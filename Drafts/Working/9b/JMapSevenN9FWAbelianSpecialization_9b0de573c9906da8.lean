import JMapSevenN9FWProductTransport
import N9FWGeometricConnected
import Q484.HeightFull.ActionRankProperPower

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 8192

section
variable {K L : Type} [Field K] [Field L] (A : AbelianVariety K)
    (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)

noncomputable def n9FWActualAbelian : AbelianVariety L where
  variety := fwRepresentedBase A s k
  group := fwRepresentedGroup A s k
  comm := fwRepresentedComm A s k
  smooth := by
    haveI : Smooth (incidencePower (Fin k) A.variety).hom :=
      Q484.Height.goodLineFanProperty (@Smooth.{0}) (fun _ => by intros; infer_instance)
        (Pi.π (fun _ : Fin k => A.variety))
        (limit.isLimit (Discrete.functor (fun _ : Fin k => A.variety)))
        (fun _ => by infer_instance)
    change Smooth (pullback.snd (incidencePower (Fin k) A.variety).hom s)
    infer_instance
  proper := by
    haveI : IsProper (incidencePower (Fin k) A.variety).hom :=
      Q484.HeightFull.actionRankProperPower A.variety (Fin k)
    change IsProper (pullback.snd (incidencePower (Fin k) A.variety).hom s)
    infer_instance
  connected := fwGeometricConnected A s k
