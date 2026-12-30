import Q484.TenBridge.Surface
import Q484.Rank.CounterGeometry
import Q484.Rank.CounterRational

namespace Q484.Unnumbered
open Q484.Geometry Q484.Rank Q484.Curve Q484.TenBridge CategoryTheory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Q484.TangentBase Q484.Spread AlgebraicGeometry
set_option maxHeartbeats 4200000 in
theorem n37DirectIndependence [DecidableEq (AlgebraicClosure ℚ)] (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    (nl : ShortNagellLutz) (r : (AlgebraicClosure ℚ)) (hr : r ^ 2 = 5)
    (B : AbelianVariety ℚ) (q : Fin 2 → (B.variety ⟶ E.variety))
    (ρ : Fin 2 → ((powerBaseObject B).variety ⟶ (powerBaseObject E).variety))
    (_hbase : ∀ i, ρ i = (Over.pullback (fieldSpecMap ℚ (AlgebraicClosure ℚ))).map (q i))
    (hρ : ∀ i, IsMonHom (ρ i)) (X : Fin 2 → (powerBaseObject B).points) :
    let x := counterTwist r hr counterP
    let J := ellipticCM algebraicI algebraicI_sq
    let e := (c.coordinates.t (AlgebraicClosure ℚ)).symm.trans (extendedPoints E)
    (X 0).toMul ≫ ρ 0 = (e x).toMul →
    (X 1).toMul ≫ ρ 0 = (e (J x)).toMul →
    ∀ a b : ℤ, a • X 0 + b • X 1 = 0 → a = 0 ∧ b = 0 := by
  intro x J e h00 h10 a b hab
  letI : IsMonHom (ρ 0) := hρ 0
  let π := (powerBaseObject B).trivialExtension.pointMap
    (powerBaseObject E).trivialExtension (ρ 0)
  have hP : π (X 0) = e x := congrArg Additive.ofMul h00
  have hQ : π (X 1) = e (J x) := congrArg Additive.ofMul h10
  have h := congrArg π hab
  rw [map_add, map_zsmul, map_zsmul, map_zero, hP, hQ] at h
  have hi : ∀ n : ℤ, n • x = 0 → n = 0 :=
    counterTwist_infinite r hr (nagellLutz_specialize nl)
  apply counter_point_independence x J (ellipticCM_square algebraicI algebraicI_sq x) hi a b
  apply e.injective
  rw [map_add, map_zsmul, map_zsmul, map_zero]
  exact h

#print axioms n37DirectIndependence
end Q484.Unnumbered
