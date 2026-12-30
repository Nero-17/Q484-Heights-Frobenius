import Q484.TenBridge.Surface
import Q484.Rank.CounterGeometry
import Q484.Rank.CounterRational

namespace Q484.Unnumbered
open Q484.Geometry Q484.Rank Q484.Curve Q484.TenBridge CategoryTheory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Q484.TangentBase Q484.Spread AlgebraicGeometry
set_option maxHeartbeats 4200000 in
theorem n37PairProjection (B E : AbelianVariety ℚ)
    (ρ : Fin 2 → ((powerBaseObject B).variety ⟶ (powerBaseObject E).variety))
    (hρ : ∀ i, IsMonHom (ρ i)) (X : Fin 2 → (powerBaseObject B).points)
    (P Q : (powerBaseObject E).points)
    (h00 : (X 0).toMul ≫ ρ 0 = P.toMul) (h10 : (X 1).toMul ≫ ρ 0 = Q.toMul)
    (h01 : (X 0).toMul ≫ ρ 1 = Q.toMul) (h11 : (X 1).toMul ≫ ρ 1 = (-P).toMul) :
    ∀ a b : ℤ, a • X 0 + b • X 1 = 0 →
      a • P + b • Q = 0 ∧ a • Q + b • (-P) = 0 := by
  intro a b hab
  have project (i : Fin 2) (U V : (powerBaseObject E).points)
      (hU : (X 0).toMul ≫ ρ i = U.toMul) (hV : (X 1).toMul ≫ ρ i = V.toMul) :
      a • U + b • V = 0 := by
    letI : IsMonHom (ρ i) := hρ i
    let π := (powerBaseObject B).trivialExtension.pointMap
      (powerBaseObject E).trivialExtension (ρ i)
    have h₀ : π (X 0) = U := congrArg Additive.ofMul hU
    have h₁ : π (X 1) = V := congrArg Additive.ofMul hV
    have h := congrArg π hab
    rw [map_add, map_zsmul, map_zsmul, map_zero, h₀, h₁] at h
    exact h
  exact ⟨project 0 P Q h00 h10, project 1 Q (-P) h01 h11⟩

#print axioms n37PairProjection
end Q484.Unnumbered
