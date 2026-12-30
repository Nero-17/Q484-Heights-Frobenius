import Q484.Rank.CounterRational

namespace Q484.Unnumbered
open CategoryTheory Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option maxHeartbeats 1400000 in
theorem n37ActualProjection (B E : AbelianVariety ℚ)
    (ρ₀ : (powerBaseObject B).variety ⟶ (powerBaseObject E).variety)
    [IsMonHom ρ₀] (X : Fin 2 → (powerBaseObject B).points)
    (P Q : (powerBaseObject E).points)
    (h₀ : (X 0).toMul ≫ ρ₀ = P.toMul)
    (h₁ : (X 1).toMul ≫ ρ₀ = Q.toMul) :
    (∀ a b : ℤ, a • X 0 + b • X 1 = 0 → a • P + b • Q = 0) ∧
    ((∀ a b : ℤ, a • P + b • Q = 0 → a = 0 ∧ b = 0) →
      ∀ a b : ℤ, a • X 0 + b • X 1 = 0 → a = 0 ∧ b = 0) := by
  let q := (powerBaseObject B).trivialExtension.pointMap
    (powerBaseObject E).trivialExtension ρ₀
  have hP : q (X 0) = P := congrArg Additive.ofMul h₀
  have hQ : q (X 1) = Q := congrArg Additive.ofMul h₁
  have project (a b : ℤ) (h : a • X 0 + b • X 1 = 0) :
      a • P + b • Q = 0 := by
    have hz := congrArg q h
    rw [map_add, map_zsmul, map_zsmul, map_zero, hP, hQ] at hz
    exact hz
  exact ⟨project, fun hind a b h => hind a b (project a b h)⟩

#print axioms n37ActualProjection
end Q484.Unnumbered
