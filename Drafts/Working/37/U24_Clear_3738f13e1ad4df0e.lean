import U24_FW

namespace Q484.Unnumbered
open MvPolynomial Matrix

theorem u24_Clear {k K : Type*} [Field k] [Field K] [Algebra k K]
    (R₀ Bp : Matrix (Fin 2) (Fin 2) K)
    (fw : ∀ (q : MvPolynomial (Fin 2 × Fin 2) k) (d : ℕ) (w : ℕ × ℕ),
      0 < d → q.IsHomogeneous d → IsWeightedHomogeneous ordinaryWeight q w →
      q ≠ 0 → aeval (fun s => (R₀ *ᵥ (Bp *ᵥ Pi.single s.2 1)) s.1) q ≠ 0) :
    (∀ i j, (R₀ * Bp) i j ≠ 0) ∧
    AlgebraicIndependent k (fun i => (R₀ * Bp) i 0 / (R₀ * Bp) i 1) := by
  exact ordinary_ratios R₀ Bp (u24_FW R₀ Bp fw).1

end Q484.Unnumbered
