import FT15UltraCouplingWords

namespace Q484.Tensor

theorem ft15UltraPolynomialActual : ∀ {I F K : Type} [Fintype I] [CommSemiring F] [NormedField K]
    (p : MvPolynomial I F) (ρ : F →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (x y : I → K) (B P C : ℝ), 1 ≤ B → 0 ≤ C →
    (∀ i, ‖x i‖ ≤ B) → (∀ i, ‖y i‖ ≤ B) →
    (∀ i, ‖x i - y i‖ ≤ (2 : ℝ) ^ (-30 * P)) →
    (∀ d ∈ p.support, ‖ρ (MvPolynomial.coeff d p)‖ * B ^ (∑ i, d i) ≤ C) →
    (∃ w : (I →₀ ℕ) → List I, (∀ d, (w d).length = ∑ i, d i) ∧
      ∀ z : I → K, MvPolynomial.eval₂ ρ z p =
        ∑ d ∈ p.support, ρ (MvPolynomial.coeff d p) * ((w d).map z).prod) →
    ‖MvPolynomial.eval₂ ρ x p - MvPolynomial.eval₂ ρ y p‖ ≤ C * (2 : ℝ) ^ (-30 * P) := by
  intro I F K instI instF instK p ρ ultra x y B P C hB hC hx hy he hc
  rintro ⟨w, hw, evals⟩
  rw [evals x, evals y]
  refine ft15UltraCouplingWords ultra x y B P C p.support
    (fun d => ρ (MvPolynomial.coeff d p)) w hB hC hx hy he ?_
  intro d hd
  rw [hw d]
  exact hc d hd

end Q484.Tensor
