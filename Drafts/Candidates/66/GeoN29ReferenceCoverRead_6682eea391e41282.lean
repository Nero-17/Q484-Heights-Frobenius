import Q484.CrystalFull.TransportReferenceValue
import GeoN29LevelCoverRows

namespace Q484.Height.GeoN29
open Q484.Crystal
set_option maxHeartbeats 6500000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency true

theorem referenceCoverRead
  {R : Type} [CommRing R] {I : Ideal R} (g : DividedPowers I)
    (p n : ℕ)
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]

   {V JW U S : Type} [CommRing V] [CommRing JW]
  [CommRing U] [CommRing S]
  [Algebra R V] [Algebra R JW]
  [Algebra R U] [Algebra R S]
  [Algebra W.CoordinateRing JW] [Algebra (pdInfinityRing W) JW] [Algebra V JW] [Algebra (pdAffineIntersection W) JW] [Algebra (pdInfinityRing W) V]
  [IsScalarTower R W.CoordinateRing JW] [IsScalarTower R (pdInfinityRing W) JW] [IsScalarTower R V JW]
  [IsScalarTower R (pdAffineIntersection W) JW] [IsScalarTower R (pdInfinityRing W) V]
  [IsScalarTower W.CoordinateRing (pdAffineIntersection W) JW] [IsScalarTower (pdInfinityRing W) (pdAffineIntersection W) JW] [IsScalarTower (pdInfinityRing W) V JW]
  [Algebra V S] [Algebra W.CoordinateRing S] [Algebra U S] [Algebra JW S] [Algebra W.CoordinateRing U]
  [IsScalarTower R V S] [IsScalarTower R W.CoordinateRing S] [IsScalarTower R U S]
  [IsScalarTower R JW S] [IsScalarTower R W.CoordinateRing U]
  [IsScalarTower V JW S] [IsScalarTower W.CoordinateRing JW S] [IsScalarTower W.CoordinateRing U S]
  (B : pdInfinityRing W) (C D : W.CoordinateRing)
  [IsLocalization.Away (traceFrobZ W) (pdAffineIntersection W)] [IsLocalization.Away B V]
  [IsLocalization.Away (traceFrobZ W * B) JW]
  [IsLocalization.Away (algebraMap (pdInfinityRing W) V (traceFrobZ W)) JW]
  [IsLocalization.Away (traceFrobY W * C) JW] [IsLocalization.Away D U]
  [IsLocalization.Away ((traceFrobY W * C) * D) S]
  [IsLocalization.Away (algebraMap W.CoordinateRing U (traceFrobY W * C)) S]
  (cp : IsCoprime (traceFrobZ W) B) (cd : IsCoprime (traceFrobY W * C) D)
  (w : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
    U V S PUnit.{1} PUnit.{1} (ULift.{0} Bool)) (hw : w.realized g (p^n)) :
  ∃ Z : {M : Matrix (Fin 2) (Fin 2) R // TransportReferenceValue g p n W M},
    Z.val = transportLiftMatrix (traceTransportBasis W).equiv ((traceTransportBasis W).equiv.trans (transportDoubleRefine R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) V JW U S (traceFrobZ W) B (traceFrobY W * C) D cp cd)) (w.homologyMap PUnit.unit PUnit.unit) ∧
    Z.val = (LinearMap.toMatrix ((Module.Basis.finTwoProd R).map (traceTransportBasis W).equiv) ((Module.Basis.finTwoProd R).map (traceTransportBasis W).equiv) ((transportDoubleRefine R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) V JW U S (traceFrobZ W) B (traceFrobY W * C) D cp cd).symm.toLinearMap.comp (w.homologyMap PUnit.unit PUnit.unit))).transpose := by
  refine ⟨⟨transportLiftMatrix (traceTransportBasis W).equiv ((traceTransportBasis W).equiv.trans (transportDoubleRefine R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) V JW U S (traceFrobZ W) B (traceFrobY W * C) D cp cd)) (w.homologyMap PUnit.unit PUnit.unit),
    .mk (JW:=JW) (traceFrobZ W) B (traceFrobY W * C) D cp cd w PUnit.unit PUnit.unit hw⟩, rfl, ?_⟩
  exact levelCoverRows (traceTransportBasis W).equiv (transportDoubleRefine R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) V JW U S (traceFrobZ W) B (traceFrobY W * C) D cp cd) (w.homologyMap PUnit.unit PUnit.unit)
    Unit.unit (fun _ : Unit => ((transportDoubleRefine R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) V JW U S (traceFrobZ W) B (traceFrobY W * C) D cp cd).symm.toLinearMap.comp (w.homologyMap PUnit.unit PUnit.unit))) rfl ((Module.Basis.finTwoProd R).map (traceTransportBasis W).equiv) rfl

end Q484.Height.GeoN29
