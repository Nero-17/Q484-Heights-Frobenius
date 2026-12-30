import Q484.CrystalFull.TransportActualChange
import Q484.HeightFull.ShortIntegralModels

open Q484.Crystal Q484.HeightFull
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

theorem Q484.Crystal.n22ChangedPointTorsion :
∀ (F : Type) [Field F] [NumberField F] [DecidableEq F]
  (W : WeierstrassCurve F) [W.IsElliptic]
  (a : WeierstrassCurve.VariableChange F) (N : ℕ) (P : W.toAffine.Point),
  N • P = 0 → N • Q484.Crystal.traceChangePoint W a P = 0 := by
  intro F _ _ _ W _ a N P ht
  classical
  let σ := algebraMap F (AlgebraicClosure F)
  obtain ⟨e, coords, _, _⟩ := transport_actual_change_to (W.map σ) (a.map σ)
    ((a • W).map σ) (by rw [WeierstrassCurve.map_variableChange])
  have comm : e (integralPointMap W σ P) =
      integralPointMap (a • W) σ (traceChangePoint W a P) := by
    cases P with
    | zero =>
      change e (integralPointMap W σ 0) = integralPointMap (a • W) σ 0
      rw [map_zero, map_zero, map_zero]
    | some x y h =>
      have hp : integralPointMap W σ (.some x y h) ≠ 0 := by
        intro he
        exact WeierstrassCurve.Affine.Point.some_ne_zero h
          (integralPointMap_inj W σ (he.trans (map_zero _).symm))
      have hq : traceChangePoint W a (.some x y h) ≠ 0 :=
        WeierstrassCurve.Affine.Point.some_ne_zero ((trace_change_iff W a x y).mpr h)
      apply affineCoords_inj ((a • W).map σ).toAffine
      · exact fun he => hp (e.injective (he.trans (map_zero e).symm))
      · exact fun he => hq (integralPointMap_inj (a • W) σ (he.trans (map_zero _).symm))
      have hc := coords _ hp
      funext b
      cases b
      · rw [hc.1]
        change traceChangeX (a.map σ) (σ x) = σ (traceChangeX a x)
        simp only [traceChangeX, WeierstrassCurve.VariableChange.map,
          Units.coe_map_inv, MonoidHom.coe_ofClass, map_mul, map_pow, map_sub]
      · rw [hc.2]
        change traceChangeY (a.map σ) (σ x) (σ y) = σ (traceChangeY a x y)
        simp only [traceChangeY, WeierstrassCurve.VariableChange.map,
          Units.coe_map_inv, MonoidHom.coe_ofClass, map_mul, map_pow, map_sub]
  apply integralPointMap_inj (a • W) σ
  rw [map_nsmul, ← comm, ← map_nsmul, ← map_nsmul, ht, map_zero, map_zero, map_zero]
