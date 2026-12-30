import GeoN29RationalGenerator
import GeoN29AlgebraicEigen

namespace Q484.Height.GeoN29

theorem markedEigen {k L V H E D O R : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    [AddCommGroup V] [Module k V] [AddCommGroup H] [Module L H]
    [Field E] [Algebra ℚ E] [DivisionRing D] [Algebra ℚ D] [Ring O] [Ring R]
    (sp : O →+* R) (inj : Function.Injective sp) (inclD : R →+* D)
    (embed : Function.Injective inclD) (ι : E →ₐ[ℚ] D)
    (π₀ : O) (β : R) (α u : E) (chosen : inclD β = ι α)
    (T : O → Module.End k V) (P : Dᵐᵒᵖ →+* Module.End L H)
    (e : TensorProduct k L V ≃ₗ[L] H) (v : (k × k) ≃ₗ[k] V)
    (same : sp π₀ = β) (nonint : ∀ z : ℤ, π₀ ≠ (z : O))
    (compare : ∀ x, e ((T π₀).baseChange L x) = P (MulOpposite.op (ι α)) (e x))
    (b c : ℤ) (rel : π₀ ^ 2 + (b : O) * π₀ + (c : O) = 0)
    (coords : ∃ r s : ℚ, α = algebraMap ℚ E r + algebraMap ℚ E s * u)
    (a : k) (sep : a ≠ -a)
    (square : ∀ x : H, P (MulOpposite.op (ι u)) (P (MulOpposite.op (ι u)) x) =
      (algebraMap k L a) ^ 2 • x)
    (ns : ∀ r : L, ¬ ∀ x : H, P (MulOpposite.op (ι u)) x = r • x) :
    (∀ q : ℚ, ι α ≠ algebraMap ℚ D q) ∧
    ∃ d : Module.Basis (Fin 2) k V,
      P (MulOpposite.op (ι u)) (((d.baseChange L).map e) 0) =
        algebraMap k L a • (((d.baseChange L).map e) 0) ∧
      P (MulOpposite.op (ι u)) (((d.baseChange L).map e) 1) =
        (-algebraMap k L a) • (((d.baseChange L).map e) 1) := by
  have image : (inclD.comp sp) π₀ = ι α := by
    change inclD (sp π₀) = ι α
    rw [same, chosen]
  obtain ⟨irrational, span⟩ := rationalGenerator (inclD.comp sp) (embed.comp inj)
    ι π₀ α u image nonint b c rel coords
  exact ⟨irrational, algebraicEigen ι P ((Module.Basis.finTwoProd k).map v)
    e α u span (T π₀) compare a sep square ns⟩

end Q484.Height.GeoN29
