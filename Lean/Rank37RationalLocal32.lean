import Rank37LocalField30
import Mathlib

namespace Q484.Unnumbered
open CategoryTheory CategoryTheory.Limits Q484.Geometry Q484.Curve Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj
local notation "Ω" => AlgebraicClosure ℚ
local notation "GeoPoints" => WeierstrassCurve.Affine.Point (descentCurve Ω)

set_option maxHeartbeats 3600000 in
theorem n37RationalLocal32 [DecidableEq Ω] (model : CounterModel) (nl : CounterNagellLutz)
    (r : Ω) (hr : r ^ 2 = 5) :
    let x := counterTwist r hr counterP
    let J := ellipticCM algebraicI algebraicI_sq
    let e := (model.c.t Ω).symm.trans (extendedPoints model.E)
    let P := e x
    let Q := e (J x)
    let A := powerBaseObject model.E
    ∃ (B : AbelianVariety ℚ) (q : Fin 2 → (B.variety ⟶ model.E.variety)),
      (∀ i, IsMonHom (q i)) ∧
      Nonempty (IsLimit (Fan.mk (f := fun _ : Fin 2 => model.E.variety) B.variety q)) ∧
      Module.finrank ℚ (lieSpace B.variety B.origin) = 2 ∧
      ∃ π : Fin 2 → ((powerBaseObject B).variety ⟶ A.variety),
      (∀ i, π i = (Over.pullback (fieldSpecMap ℚ Ω)).map (q i)) ∧
      (∀ i, IsMonHom (π i)) ∧
      Nonempty (IsLimit (Fan.mk (f := fun _ : Fin 2 => A.variety) (powerBaseObject B).variety π)) ∧
      ∃ X : Fin 2 → (powerBaseObject B).points,
      (X 0).toMul ≫ π 0 = P.toMul ∧ (X 0).toMul ≫ π 1 = Q.toMul ∧
      (X 1).toMul ≫ π 0 = Q.toMul ∧ (X 1).toMul ≫ π 1 = (-P).toMul ∧
      (∀ a b : ℤ, a • X 0 + b • X 1 = 0 → a = 0 ∧ b = 0) ∧
      ∃ C₀ : model.E.parameters (Fin 1), model.E.goodParameters C₀ ∧
      ∃ C : A.parameters (Fin 1), A.goodParameters C ∧
      C = Q484.Spread.pullChart C₀ (Q484.TangentBase.baseProj model.E.variety Ω)
        model.rationalChart_origin ∧
      ∀ (p : ℕ) [Fact p.Prime],
      letI : Algebra Ω (PadicComplex p) :=
        (IsAlgClosed.lift : Ω →ₐ[ℚ] PadicComplex p).toRingHom.toAlgebra
      ∃ log : A.points →+ (Fin 1 → (PadicComplex p)), A.normalizedLog p C log ∧
        let Y := Matrix.of fun i j => log (Additive.ofMul ((X j).toMul ≫ π i)) 0
        let u := log P 0
        ∃ s : (PadicComplex p), s ^ 2 = -1 ∧ u ≠ 0 ∧ log Q 0 = s * u ∧
          Y = counterMatrix u (s * u) ∧ (∀ i : Fin 2, Y i 1 = s * Y i 0) ∧
          LinearIndependent ℚ ![u, s * u] ∧ Y.rank = 1 ∧ structuralRank ℚ Y = 2 := by
  intro x J e P Q A
  obtain ⟨B,q,hq,hlim,hdim,π,hbase,hπ,hl,X,h00,h01,h10,h11,hind,hcharts⟩ :=
    n37LocalField30 model nl r hr
  obtain ⟨C₀,h₀⟩ := model.rationalParameters
  exact ⟨B,q,hq,hlim,hdim,π,hbase,hπ,hl,X,h00,h01,h10,h11,hind,C₀,h₀,hcharts C₀ h₀⟩

set_option maxHeartbeats 3600000 in
theorem n37RationalAllPrimes32 : (open CategoryTheory CategoryTheory.Limits Q484.Geometry Q484.Curve Q484.Rank in open scoped CategoryTheory.MonObj CategoryTheory.Obj in ∀ [DecidableEq (AlgebraicClosure ℚ)] (model : CounterModel) (nl : CounterNagellLutz)
    , ∃ (r : (AlgebraicClosure ℚ)) (hr : r ^ 2 = 5),
    let x := counterTwist r hr counterP
    let J := ellipticCM algebraicI algebraicI_sq
    let e := (model.c.t (AlgebraicClosure ℚ)).symm.trans (extendedPoints model.E)
    let P := e x
    let Q := e (J x)
    let A := powerBaseObject model.E
    ∃ (B : AbelianVariety ℚ) (q : Fin 2 → (B.variety ⟶ model.E.variety)),
      (∀ i, IsMonHom (q i)) ∧
      Nonempty (IsLimit (Fan.mk (f := fun _ : Fin 2 => model.E.variety) B.variety q)) ∧
      Module.finrank ℚ (lieSpace B.variety B.origin) = 2 ∧
      ∃ π : Fin 2 → ((powerBaseObject B).variety ⟶ A.variety),
      (∀ i, π i = (Over.pullback (fieldSpecMap ℚ (AlgebraicClosure ℚ))).map (q i)) ∧
      (∀ i, IsMonHom (π i)) ∧
      Nonempty (IsLimit (Fan.mk (f := fun _ : Fin 2 => A.variety) (powerBaseObject B).variety π)) ∧
      ∃ X : Fin 2 → (powerBaseObject B).points,
      (X 0).toMul ≫ π 0 = P.toMul ∧ (X 0).toMul ≫ π 1 = Q.toMul ∧
      (X 1).toMul ≫ π 0 = Q.toMul ∧ (X 1).toMul ≫ π 1 = (-P).toMul ∧
      (∀ a b : ℤ, a • X 0 + b • X 1 = 0 → a = 0 ∧ b = 0) ∧
      ∃ C₀ : model.E.parameters (Fin 1), model.E.goodParameters C₀ ∧
      ∃ C : A.parameters (Fin 1), A.goodParameters C ∧
      C = Q484.Spread.pullChart C₀ (Q484.TangentBase.baseProj model.E.variety (AlgebraicClosure ℚ))
        model.rationalChart_origin ∧
      ∀ (p : ℕ) [Fact p.Prime],
      letI : Algebra (AlgebraicClosure ℚ) (PadicComplex p) :=
        (IsAlgClosed.lift : (AlgebraicClosure ℚ) →ₐ[ℚ] PadicComplex p).toRingHom.toAlgebra
      ∃ log : A.points →+ (Fin 1 → (PadicComplex p)), A.normalizedLog p C log ∧
        let Y := Matrix.of fun i j => log (Additive.ofMul ((X j).toMul ≫ π i)) 0
        let u := log P 0
        ∃ s : (PadicComplex p), s ^ 2 = -1 ∧ u ≠ 0 ∧ log Q 0 = s * u ∧
          Y = counterMatrix u (s * u) ∧ (∀ i : Fin 2, Y i 1 = s * Y i 0) ∧
          LinearIndependent ℚ ![u, s * u] ∧ Y.rank = 1 ∧ structuralRank ℚ Y = 2) := by
  intro _ model nl
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (5 : Ω) zero_lt_two
  exact ⟨r,hr,n37RationalLocal32 model nl r hr⟩

#print axioms n37RationalLocal32
#print axioms n37RationalAllPrimes32
end Q484.Unnumbered
