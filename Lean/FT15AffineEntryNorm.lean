import Mathlib

namespace Q484.Quant

theorem ft15AffineEntryNorm {ι S K : Type} [Fintype ι] [Field K]
    (τ : K) (U : S → Matrix ι ι K) (H : ℝ)
    (hτ : ∀ φ : K →+* ℂ, ‖φ τ‖ ≤ H)
    (hU : ∀ (φ : K →+* ℂ) σ i, (∑ j, ‖φ (U σ i j)‖) ≤ H) :
    let entry : S → (Unit ⊕ (ι ⊕ (ι × ι))) → MvPolynomial ι K :=
      fun σ => Sum.elim (fun _ => MvPolynomial.C τ) (Sum.elim
        (fun i => ∑ j, MvPolynomial.C (-U σ i j) * MvPolynomial.X j)
        (fun ij => MvPolynomial.C (U σ ij.1 ij.2)))
    ∀ (σ : S) (φ : K →+* ℂ) (y : ι → ℂ) (j : Unit ⊕ (ι ⊕ (ι × ι))),
      (∀ i, ‖y i‖ ≤ 1) → ‖MvPolynomial.eval₂Hom φ y (entry σ j)‖ ≤ H := by
  classical
  intro entry σ φ y j hy
  rcases j with (_ | (i | ij))
  · change ‖MvPolynomial.eval₂Hom φ y (MvPolynomial.C τ)‖ ≤ H
    rw [MvPolynomial.eval₂Hom_C]
    exact hτ φ
  · change ‖MvPolynomial.eval₂Hom φ y
      (∑ j, MvPolynomial.C (-U σ i j) * MvPolynomial.X j)‖ ≤ H
    rw [map_sum]
    refine (norm_sum_le _ _).trans (le_trans ?_ (hU φ σ i))
    refine Finset.sum_le_sum ?_
    intro j _
    rw [map_mul, MvPolynomial.eval₂Hom_C, map_neg, norm_mul, norm_neg]
    have hx : MvPolynomial.eval₂Hom φ y (MvPolynomial.X j) = y j := by simp
    rw [hx]
    exact mul_le_of_le_one_right (norm_nonneg _) (hy j)
  · change ‖MvPolynomial.eval₂Hom φ y (MvPolynomial.C (U σ ij.1 ij.2))‖ ≤ H
    rw [MvPolynomial.eval₂Hom_C]
    exact (Finset.single_le_sum (f := fun j => ‖φ (U σ ij.1 j)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ ij.2)).trans (hU φ σ ij.1)

end Q484.Quant
