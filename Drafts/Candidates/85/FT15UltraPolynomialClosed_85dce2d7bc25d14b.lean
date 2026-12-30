import FT15UltraPolynomialActual
import FT15CommonWordExpansionCoeff

namespace Q484.Tensor

theorem ft15UltraPolynomialClosed : ∀ {I F K : Type} [Fintype I] [CommSemiring F] [NormedField K]
    (p : MvPolynomial I F) (ρ : F →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (x y : I → K) (B P C : ℝ), 1 ≤ B → 0 ≤ C →
    (∀ i, ‖x i‖ ≤ B) → (∀ i, ‖y i‖ ≤ B) →
    (∀ i, ‖x i - y i‖ ≤ (2 : ℝ) ^ (-30 * P)) →
    (∀ d ∈ p.support, ‖ρ (MvPolynomial.coeff d p)‖ * B ^ (∑ i, d i) ≤ C) →
    ‖MvPolynomial.eval₂ ρ x p - MvPolynomial.eval₂ ρ y p‖ ≤ C * (2 : ℝ) ^ (-30 * P) := by
  intro I F K instI instF instK p ρ ultra x y B P C hB hC hx hy he hc
  exact ft15UltraPolynomialActual p ρ ultra x y B P C hB hC hx hy he hc
    (ft15CommonWordExpansionCoeff p ρ)

end Q484.Tensor
