import Q484.TenBridge.Surface
import Q484.Rank.CounterGeometry

namespace Q484.Unnumbered
open Q484.Geometry Q484.Rank Q484.Curve Q484.TenBridge CategoryTheory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
local notation "Ω" => AlgebraicClosure ℚ

set_option maxHeartbeats 2000000 in
theorem n37FixedRootPoint [DecidableEq Ω]
    (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    (nl : ShortNagellLutz) (r : Ω) (hr : r ^ 2 = 5) :
    let x := counterTwist r hr counterP
    let J := ellipticCM algebraicI algebraicI_sq
    let e := (c.coordinates.t Ω).symm.trans (extendedPoints E)
    (∀ n : ℤ, n • x = 0 → n = 0) ∧
    J (J x) = -x ∧
    (∀ a b : ℤ, a • x + b • J x = 0 → a = 0 ∧ b = 0) ∧
    (∀ n : ℤ, n • e x = 0 → n = 0) ∧
    (∀ a b : ℤ, a • e x + b • e (J x) = 0 → a = 0 ∧ b = 0) := by
  intro x J e
  have hinf : ∀ n : ℤ, n • x = 0 → n = 0 :=
    counterTwist_infinite r hr (nagellLutz_specialize nl)
  have hs : J (J x) = -x := ellipticCM_square algebraicI algebraicI_sq x
  have hind := counter_point_independence x J hs hinf
  refine ⟨hinf, hs, hind, ?_, ?_⟩
  · intro n h
    apply hinf n
    apply e.injective
    rw [map_zsmul, map_zero]
    exact h
  · intro a b h
    apply hind a b
    apply e.injective
    rw [map_add, map_zsmul, map_zsmul, map_zero]
    exact h

#print axioms n37FixedRootPoint
end Q484.Unnumbered
