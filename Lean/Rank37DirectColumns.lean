import Q484.Rank.CounterRational

namespace Q484.Unnumbered
open CategoryTheory CategoryTheory.Limits Q484.Geometry Q484.Curve Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj
local notation "Ω" => AlgebraicClosure ℚ
local notation "GeoPoints" => WeierstrassCurve.Affine.Point (descentCurve Ω)

set_option maxHeartbeats 3600000 in
theorem n37DirectColumns [DecidableEq Ω] (model : CounterModel) (nl : CounterNagellLutz)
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
          Y = counterMatrix u (s * u) ∧ (∀ i : Fin 2, Y i 1 = s * Y i 0) ∧
          LinearIndependent ℚ ![u, s * u] ∧ Y.rank = 1 ∧ structuralRank ℚ Y = 2 := by
  intro x J e P Q A
  have hinf : ∀ n : ℤ, n • x = 0 → n = 0 := counterTwist_infinite r hr nl
  have hj : ∀ z, J (J z) = -z := ellipticCM_square algebraicI algebraicI_sq
  obtain ⟨B,q,hq,hlim,hdim,π,hbase,hπ,hl,X,hX,hM⟩ := counter_surface model.E model.dimension P Q
  refine ⟨B,q,hq,hlim,hdim,π,hbase,hπ,hl,X,hX 0 0,hX 1 0,hX 0 1,hX 1 1,?_,?_⟩
  · intro a b hab
    letI : IsMonHom (π 0) := hπ 0
    let pr := (powerBaseObject B).trivialExtension.pointMap A.trivialExtension (π 0)
    have h0 : pr (X 0) = P := congrArg Additive.ofMul (hX 0 0)
    have h1 : pr (X 1) = Q := congrArg Additive.ofMul (hX 0 1)
    have rel := congrArg pr hab
    rw [map_add, map_zsmul, map_zsmul, map_zero, h0, h1] at rel
    apply counter_point_independence x J (hj x) hinf a b
    apply e.injective
    rw [map_add, map_zsmul, map_zsmul, map_zero]
    exact rel
  intro C₀ h₀
  obtain ⟨C,hC,heC⟩ := model.rationalChart C₀ h₀
  refine ⟨C,hC,heC,?_⟩
  intro p hp L hL hchar hc halg hnorm
  obtain ⟨log,hn,_⟩ := A.exists_unique_normalizedLog (L := L) p C hC
  refine ⟨log,hn,?_⟩
  intro Y
  let ℓ : A.points →+ L := (Pi.evalAddMonoidHom (fun _ : Fin 1 => L) 0).comp log
  have he : Y = counterMatrix (log P 0) (log Q 0) := hM L ℓ
  let eA : GeoPoints ≃+ (powerBaseObject model.E).points := e
  obtain ⟨a,ha⟩ := ellipticScalarLog model.E (model.c.t Ω) model.hi C hC p log hn
  have hs (z : GeoPoints) : log (eA (J z)) 0 = a * log (eA z) 0 := ha z
  have hu : log (eA x) 0 ≠ 0 := by
    intro hz
    apply nonTorsionLog _ p C hC log hn (eA x) (fun m hm => hinf m (eA.injective (by
      rw [map_zsmul, map_zero]
      exact hm)))
    funext i
    rw [Subsingleton.elim i 0]
    exact hz
  have hsquare : a ^ 2 = -1 := by
    have h := hs (J x)
    rw [hj, map_neg, map_neg, Pi.neg_apply, hs x] at h
    apply mul_right_cancel₀ hu
    rw [sq, mul_assoc, neg_one_mul, ← h]
  intro u
  have hQ : log Q 0 = a * u := hs x
  have hY : Y = counterMatrix u (a * u) := by
    exact he.trans (congrArg (counterMatrix u) hQ)
  have hli : LinearIndependent ℚ ![u, a * u] := counter_linearIndependent hu hsquare
  refine ⟨a, hsquare, hu, hQ, hY, ?_, hli, ?_, ?_⟩
  · intro i
    rw [hY]
    fin_cases i
    · rfl
    · change -u = a * (a * u)
      rw [← mul_assoc, ← sq, hsquare, neg_one_mul]
  · rw [hY]
    exact counter_rank_one hu hsquare
  · rw [hY]
    exact counter_structural _ _ hli

#print axioms n37DirectColumns
end Q484.Unnumbered
