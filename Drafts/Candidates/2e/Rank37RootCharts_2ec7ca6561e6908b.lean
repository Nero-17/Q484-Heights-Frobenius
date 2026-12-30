import JMapBridgeN37GeometricAllRationalCharts

namespace Q484.Unnumbered
open Q484.Geometry Q484.Rank Q484.Curve CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry Q484.TenBridge Q484.TangentBase
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
attribute [local instance] Lie.localAlgebra sectionAlgebra Lie.scalarModule Lie.scalarComm


open Q484.Spread WeierstrassCurve.Projective

theorem n37RootCharts [DecidableEq Ω]
    (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    (g : ambientBase E.variety Ω ⟶ ambientBase E.variety Ω) [IsMonHom g]
    (changeCoords : ∀ y : schemePoints (ambientBase E.variety Ω) (fieldSource Ω),
      let P := c.rep Ω ((extendedPoints E).symm y)
      let Q := c.rep Ω ((extendedPoints E).symm (Additive.ofMul (y.toMul ≫ g)))
      Q.val ≈ ![-P.val 0, algebraicI * P.val 1, P.val 2])
    (dim : Module.finrank ℚ (lieSpace E.variety E.origin) = 1)
    (nl : ShortNagellLutz) :
    ∃ (r : Ω) (hr : r ^ 2 = 5),
    let x := counterTwist r hr counterP
    let e := (c.coordinates.t Ω).symm.trans (extendedPoints E)
    let P := e x
    let Q := e (ellipticCM algebraicI algebraicI_sq x)
    let A := powerBaseObject E
    let model := CounterModel.ofRationalDimension E c.coordinates (cubicCM_geometric E c g changeCoords) dim
    ∃ (B : AbelianVariety ℚ) (q : Fin 2 → (B.variety ⟶ E.variety)),
      (∀ i, IsMonHom (q i)) ∧
      Nonempty (IsLimit (Fan.mk (f := fun _ : Fin 2 => E.variety) B.variety q)) ∧
      Module.finrank ℚ (lieSpace B.variety B.origin) = 2 ∧
      ∃ ρ : Fin 2 → ((powerBaseObject B).variety ⟶ A.variety),
      (∀ i, ρ i = (Over.pullback (fieldSpecMap ℚ Ω)).map (q i)) ∧
      (∀ i, IsMonHom (ρ i)) ∧
      Nonempty (IsLimit (Fan.mk (f := fun _ : Fin 2 => A.variety)
        (powerBaseObject B).variety ρ)) ∧
      ∃ X : Fin 2 → (powerBaseObject B).points,
      (X 0).toMul ≫ ρ 0 = P.toMul ∧ (X 0).toMul ≫ ρ 1 = Q.toMul ∧
      (X 1).toMul ≫ ρ 0 = Q.toMul ∧ (X 1).toMul ≫ ρ 1 = (-P).toMul ∧
      (∀ j : Fin 2,
        (X j).toMul ≫ ρ 1 = ((X j).toMul ≫ ρ 0) ≫ g ∧
        ((X j).toMul ≫ ρ 1) ≫ g =
          (-(Additive.ofMul ((X j).toMul ≫ ρ 0) : A.points)).toMul) ∧
      (∀ a b : ℤ, a • X 0 + b • X 1 = 0 → a = 0 ∧ b = 0) ∧
      ∀ C₀ : E.parameters (Fin 1), E.goodParameters C₀ →
      ∃ C : A.parameters (Fin 1), A.goodParameters C ∧
      C = Q484.Spread.pullChart C₀ (baseProj E.variety Ω) model.rationalChart_origin ∧
      ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
        [CompleteSpace L] [Algebra Ω L] [NormedAlgebra ℚ_[p] L],
      ∃ log : A.points →+ (Fin 1 → L), A.normalizedLog p C log ∧
        let u := log P 0
        let Y := Matrix.of fun i j => log (Additive.ofMul ((X j).toMul ≫ ρ i)) 0
        u ≠ 0 ∧ log Q 0 = algebraMap Ω L algebraicI * u ∧
        LinearIndependent ℚ ![u,log Q 0] ∧
        Y = counterMatrix u (algebraMap Ω L algebraicI * u) ∧
        Y.rank = 1 ∧ structuralRank ℚ Y = 2 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (5 : Ω) zero_lt_two
  exact ⟨r, hr, n37GeometricAllRationalCharts E c g changeCoords dim nl r hr⟩

#print axioms n37RootCharts
end Q484.Unnumbered
