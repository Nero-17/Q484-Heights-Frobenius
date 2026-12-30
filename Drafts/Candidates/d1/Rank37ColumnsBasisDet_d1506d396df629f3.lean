import Q484.Rank.CounterRational
import Q484.Rank.CounterStructural

namespace Q484.Unnumbered
open CategoryTheory CategoryTheory.Limits Q484.Geometry Q484.Curve Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj
local notation "Ω" => AlgebraicClosure ℚ
local notation "GeoPoints" => WeierstrassCurve.Affine.Point (descentCurve Ω)

set_option maxHeartbeats 3600000 in
theorem n37ColumnsBasisDet (columns : ∀ [DecidableEq Ω] (model : CounterModel) (nl : CounterNagellLutz)
    (r : Ω) (hr : r ^ 2 = 5),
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
      ∀ C₀ : model.E.parameters (Fin 1), model.E.goodParameters C₀ →
      ∃ C : A.parameters (Fin 1), A.goodParameters C ∧
      C = Q484.Spread.pullChart C₀ (Q484.TangentBase.baseProj model.E.variety Ω)
        model.rationalChart_origin ∧
      ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
        [CompleteSpace L] [Algebra Ω L] [NormedAlgebra ℚ_[p] L],
      ∃ log : A.points →+ (Fin 1 → L), A.normalizedLog p C log ∧
        let Y := Matrix.of fun i j => log (Additive.ofMul ((X j).toMul ≫ π i)) 0
        let u := log P 0
        ∃ s : L, s ^ 2 = -1 ∧ u ≠ 0 ∧ log Q 0 = s * u ∧
          Y = counterMatrix u (s * u) ∧ (∀ i : Fin 2, Y i 1 = s * Y i 0) ∧
          LinearIndependent ℚ ![u, s * u] ∧ Y.rank = 1 ∧ structuralRank ℚ Y = 2)
    (basisDet : ∀ {L : Type} [Field L] [CharZero L]
    (Y : Matrix (Fin 2) (Fin 2) L) (u s : L)
    (hs : s ^ 2 = -1) (hu : u ≠ 0)
    (hy : Y = counterMatrix u (s * u))
    (hcol : ∀ i : Fin 2, Y i 1 = s * Y i 0)
    (hli : LinearIndependent ℚ ![u,s * u]),
    let M : Fin 2 → Fin 2 × Fin 2 → ℚ :=
      ![fun z => counterMatrix (1 : ℚ) 0 z.1 z.2, fun z => counterMatrix (0 : ℚ) 1 z.1 z.2]
    let T := (structuralPolynomial ℚ M).map (algebraMap CounterPoly (FractionRing CounterPoly))
    (∀ i : Fin 2, Y i 1 = s * Y i 0) ∧
    LinearIndependent ℚ ![u,s * u] ∧
    Submodule.span ℚ (Set.range fun z : Fin 2 × Fin 2 => Y z.1 z.2) =
      Submodule.span ℚ (Set.range ![u,s * u]) ∧
    (∀ i j, Y i j = ∑ k, algebraMap ℚ L (M k (i,j)) * (![u,s * u] : Fin 2 → L) k) ∧
    T = counterMatrix (counterVar 0) (counterVar 1) ∧
    T.det = -(counterVar 0)^2 - (counterVar 1)^2 ∧
    T.rank = 2 ∧ Y.rank = 1 ∧ structuralRank ℚ Y = 2)
    [DecidableEq Ω] (model : CounterModel) (nl : CounterNagellLutz)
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
      ∀ C₀ : model.E.parameters (Fin 1), model.E.goodParameters C₀ →
      ∃ C : A.parameters (Fin 1), A.goodParameters C ∧
      C = Q484.Spread.pullChart C₀ (Q484.TangentBase.baseProj model.E.variety Ω)
        model.rationalChart_origin ∧
      ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
        [CompleteSpace L] [Algebra Ω L] [NormedAlgebra ℚ_[p] L],
      ∃ log : A.points →+ (Fin 1 → L), A.normalizedLog p C log ∧
        let Y := Matrix.of fun i j => log (Additive.ofMul ((X j).toMul ≫ π i)) 0
        let u := log P 0
        ∃ s : L, s ^ 2 = -1 ∧ u ≠ 0 ∧ log Q 0 = s * u ∧
          Y = counterMatrix u (s * u) ∧
              let M : Fin 2 → Fin 2 × Fin 2 → ℚ :=
                ![fun z => counterMatrix (1 : ℚ) 0 z.1 z.2, fun z => counterMatrix (0 : ℚ) 1 z.1 z.2]
              let T := (structuralPolynomial ℚ M).map (algebraMap CounterPoly (FractionRing CounterPoly))
              (∀ i : Fin 2, Y i 1 = s * Y i 0) ∧
              LinearIndependent ℚ ![u,s * u] ∧
              Submodule.span ℚ (Set.range fun z : Fin 2 × Fin 2 => Y z.1 z.2) =
                Submodule.span ℚ (Set.range ![u,s * u]) ∧
              (∀ i j, Y i j = ∑ k, algebraMap ℚ L (M k (i,j)) * (![u,s * u] : Fin 2 → L) k) ∧
              T = counterMatrix (counterVar 0) (counterVar 1) ∧
              T.det = -(counterVar 0)^2 - (counterVar 1)^2 ∧
              T.rank = 2 ∧ Y.rank = 1 ∧ structuralRank ℚ Y = 2 := by
  intro x J e P Q A
  obtain ⟨B,q,hq,hlim,hdim,π,hbase,hπ,hl,X,h00,h01,h10,h11,hind,charts⟩ :=
    columns model nl r hr
  refine ⟨B,q,hq,hlim,hdim,π,hbase,hπ,hl,X,h00,h01,h10,h11,hind,?_⟩
  intro C₀ h₀
  obtain ⟨C,hC,heC,logs⟩ := charts C₀ h₀
  refine ⟨C,hC,heC,?_⟩
  intro p hp L hL hchar hc halg hnorm
  obtain ⟨log,hn,hspec⟩ := logs p L
  refine ⟨log,hn,?_⟩
  intro Y u
  obtain ⟨s,hs,hu,hQ,hy,hcol,hli,_,_⟩ := hspec
  exact ⟨s,hs,hu,hQ,hy,basisDet Y u s hs hu hy hcol hli⟩

#print axioms n37ColumnsBasisDet
end Q484.Unnumbered
