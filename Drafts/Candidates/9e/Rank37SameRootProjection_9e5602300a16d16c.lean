import Q484.TenBridge.Surface
import Q484.Rank.CounterGeometry
import Q484.Rank.CounterRational

namespace Q484.Unnumbered
open Q484.Geometry Q484.Rank Q484.Curve Q484.TenBridge CategoryTheory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Q484.TangentBase Q484.Spread AlgebraicGeometry
set_option maxHeartbeats 4200000 in
theorem n37SameRootProjection (fixedRoot : ∀ [DecidableEq (AlgebraicClosure ℚ)]
    (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    (nl : ShortNagellLutz) (r : (AlgebraicClosure ℚ)) (hr : r ^ 2 = 5),
    let x := counterTwist r hr counterP
    let J := ellipticCM algebraicI algebraicI_sq
    let e := (c.coordinates.t (AlgebraicClosure ℚ)).symm.trans (extendedPoints E)
    (∀ n : ℤ, n • x = 0 → n = 0) ∧
    J (J x) = -x ∧
    (∀ a b : ℤ, a • x + b • J x = 0 → a = 0 ∧ b = 0) ∧
    (∀ n : ℤ, n • e x = 0 → n = 0) ∧
    (∀ a b : ℤ, a • e x + b • e (J x) = 0 → a = 0 ∧ b = 0))
    (projection : ∀ (B E : AbelianVariety ℚ)
    (ρ₀ : (powerBaseObject B).variety ⟶ (powerBaseObject E).variety)
    [IsMonHom ρ₀] (X : Fin 2 → (powerBaseObject B).points)
    (P Q : (powerBaseObject E).points)
    (h₀ : (X 0).toMul ≫ ρ₀ = P.toMul)
    (h₁ : (X 1).toMul ≫ ρ₀ = Q.toMul),
    (∀ a b : ℤ, a • X 0 + b • X 1 = 0 → a • P + b • Q = 0) ∧
    ((∀ a b : ℤ, a • P + b • Q = 0 → a = 0 ∧ b = 0) →
      ∀ a b : ℤ, a • X 0 + b • X 1 = 0 → a = 0 ∧ b = 0))
    [DecidableEq (AlgebraicClosure ℚ)] (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    (nl : ShortNagellLutz) (r : (AlgebraicClosure ℚ)) (hr : r ^ 2 = 5)
    (B : AbelianVariety ℚ) (q : Fin 2 → (B.variety ⟶ E.variety))
    (ρ : Fin 2 → ((powerBaseObject B).variety ⟶ (powerBaseObject E).variety))
    (hbase : ∀ i, ρ i = (Over.pullback (fieldSpecMap ℚ (AlgebraicClosure ℚ))).map (q i))
    (hρ : ∀ i, IsMonHom (ρ i)) (X : Fin 2 → (powerBaseObject B).points) :
    let x := counterTwist r hr counterP
    let J := ellipticCM algebraicI algebraicI_sq
    let e := (c.coordinates.t (AlgebraicClosure ℚ)).symm.trans (extendedPoints E)
    (X 0).toMul ≫ ρ 0 = (e x).toMul →
    (X 1).toMul ≫ ρ 0 = (e (J x)).toMul →
    ∀ a b : ℤ, a • X 0 + b • X 1 = 0 → a = 0 ∧ b = 0 := by
  intro x J e h00 h10
  letI : IsMonHom (ρ 0) := hρ 0
  exact (projection B E (ρ 0) X (e x) (e (J x)) h00 h10).2
    (fixedRoot E c nl r hr).2.2.2.2

#print axioms n37SameRootProjection
end Q484.Unnumbered
