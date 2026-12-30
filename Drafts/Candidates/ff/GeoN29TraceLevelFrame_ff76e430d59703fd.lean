import Q484.Crystal.TraceTransportBasis
import GeoN29PureFrame
import GeoN29LevelFrame

namespace Q484.Height.GeoN29
open scoped Q484.Crystal
set_option maxHeartbeats 6500000
set_option maxRecDepth 9500

theorem traceLevelFrame : ∀ {R : Type} [CommRing R] (I : Ideal R) (W : WeierstrassCurve.Affine R) [W.IsElliptic],
    ∃ e : ∀ n : ℕ, TensorProduct R (R ⧸ I^(n+1)) (Q484.Crystal.curveCech R W.CoordinateRing (Q484.Crystal.pdInfinityRing W) (Q484.Crystal.pdAffineIntersection W)).homology ≃ₗ[(R ⧸ I^(n+1))] (Q484.Crystal.curveCech (R ⧸ I^(n+1)) (W.map (algebraMap R (R ⧸ I^(n+1)))).CoordinateRing (Q484.Crystal.pdInfinityRing (W.map (algebraMap R (R ⧸ I^(n+1))))) (Q484.Crystal.pdAffineIntersection (W.map (algebraMap R (R ⧸ I^(n+1)))))).homology,
      (∀ n z, e n (TensorProduct.tmul R 1 z) = (Q484.Crystal.traceCurveExtension W (R ⧸ I^(n+1))).map z) ∧
      (∀ n : ℕ, ∀ f : TensorProduct R (R ⧸ I^(n+1)) (Q484.Crystal.curveCech R W.CoordinateRing (Q484.Crystal.pdInfinityRing W) (Q484.Crystal.pdAffineIntersection W)).homology ≃ₗ[(R ⧸ I^(n+1))] (Q484.Crystal.curveCech (R ⧸ I^(n+1)) (W.map (algebraMap R (R ⧸ I^(n+1)))).CoordinateRing (Q484.Crystal.pdInfinityRing (W.map (algebraMap R (R ⧸ I^(n+1))))) (Q484.Crystal.pdAffineIntersection (W.map (algebraMap R (R ⧸ I^(n+1)))))).homology,
        (∀ z, f (TensorProduct.tmul R 1 z) = (Q484.Crystal.traceCurveExtension W (R ⧸ I^(n+1))).map z) → f = e n) ∧
      ∀ n : ℕ, (((Module.Basis.finTwoProd R).map (Q484.Crystal.traceTransportBasis W).equiv).baseChange (R ⧸ I^(n+1))).map (e n) =
        (Module.Basis.finTwoProd (R ⧸ I^(n+1))).map (Q484.Crystal.traceTransportBasis (W.map (algebraMap R (R ⧸ I^(n+1))))).equiv := by
  intro R _ I W _
  have unique (n : ℕ) : ∃! f : TensorProduct R (R ⧸ I^(n+1)) (Q484.Crystal.curveCech R W.CoordinateRing (Q484.Crystal.pdInfinityRing W) (Q484.Crystal.pdAffineIntersection W)).homology ≃ₗ[(R ⧸ I^(n+1))] (Q484.Crystal.curveCech (R ⧸ I^(n+1)) (W.map (algebraMap R (R ⧸ I^(n+1)))).CoordinateRing (Q484.Crystal.pdInfinityRing (W.map (algebraMap R (R ⧸ I^(n+1))))) (Q484.Crystal.pdAffineIntersection (W.map (algebraMap R (R ⧸ I^(n+1)))))).homology,
      ∀ z, f (TensorProduct.tmul R 1 z) = (Q484.Crystal.traceCurveExtension W (R ⧸ I^(n+1))).map z :=
    pureFrame (Q484.Crystal.traceTransportBasis W).equiv (Q484.Crystal.traceTransportBasis (W.map (algebraMap R (R ⧸ I^(n+1))))).equiv
      (fun z => (Q484.Crystal.traceCurveExtension W (R ⧸ I^(n+1))).map z) (Q484.Crystal.trace_transport_basis_scalar W (R ⧸ I^(n+1)))
  choose e pure using fun n => (unique n).exists
  refine ⟨e, pure, ?_, ?_⟩
  · intro n f hf
    exact (unique n).unique hf (pure n)
  · exact levelFrame I (Q484.Crystal.traceTransportBasis W).equiv ((Module.Basis.finTwoProd R).map (Q484.Crystal.traceTransportBasis W).equiv) rfl
      (fun n => (Q484.Crystal.curveCech (R ⧸ I^(n+1)) (W.map (algebraMap R (R ⧸ I^(n+1)))).CoordinateRing (Q484.Crystal.pdInfinityRing (W.map (algebraMap R (R ⧸ I^(n+1))))) (Q484.Crystal.pdAffineIntersection (W.map (algebraMap R (R ⧸ I^(n+1)))))).homology) e (fun n => (Q484.Crystal.traceTransportBasis (W.map (algebraMap R (R ⧸ I^(n+1))))).equiv)
      (fun n z => (Q484.Crystal.traceCurveExtension W (R ⧸ I^(n+1))).map z) pure
      (fun n => Q484.Crystal.trace_transport_basis_scalar W (R ⧸ I^(n+1)))

end Q484.Height.GeoN29
