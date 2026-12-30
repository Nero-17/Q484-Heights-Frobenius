import U24_FW

namespace Q484.Unnumbered
open MvPolynomial Matrix

theorem u24_Lines {k K : Type*} [Field k] [Field K] [Algebra k K]
    (R₀ Bp C F : Matrix (Fin 2) (Fin 2) K)
    (basis : IsUnit R₀) (period : IsUnit Bp)
    (a : Fin 2 → K) (distinct : Function.Injective a)
    (cm : R₀ * C = diagonal a * R₀) (transport : C * Bp = Bp * F)
    (fw : ∀ (q : MvPolynomial (Fin 2 × Fin 2) k) (d : ℕ) (w : ℕ × ℕ),
      0 < d → q.IsHomogeneous d → IsWeightedHomogeneous ordinaryWeight q w →
      q ≠ 0 → aeval (fun s => (R₀ *ᵥ (Bp *ᵥ Pi.single s.2 1)) s.1) q ≠ 0) :
    (∀ i j, (R₀ * Bp) i j ≠ 0) ∧
    AlgebraicIndependent k (fun i => (R₀ * Bp) i 0 / (R₀ * Bp) i 1) ∧
    (∀ i, ((R₀ * Bp) i) ᵥ* F = a i • (R₀ * Bp) i) ∧
    (∀ (x : Fin 2 → K) (t : K), x ≠ 0 → x ᵥ* F = t • x →
      ∃ i, t = a i ∧ ∃ c : K, x = c • (R₀ * Bp) i) := by
  exact ordinary_eigenrows R₀ Bp C F basis period a distinct cm transport (u24_FW R₀ Bp fw).1

end Q484.Unnumbered
