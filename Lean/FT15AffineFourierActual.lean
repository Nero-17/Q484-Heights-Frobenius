import FT15AffinePathActual
import FT15PathFourier
import FT15FourierBudget

namespace Q484.Tensor

theorem ft15AffineFourierActual {ι S I K F : Type} [Fintype ι] [DecidableEq ι]
    [Fintype I] [DecidableEq I] [NormedField K] [Field F]
    (τ : F) (U : S → Matrix ι ι F) (σ : S) (k : ℕ) (word : I → Fin k → (Unit ⊕ (ι ⊕ (ι × ι))))
    (ρ : F →+* K) (x : ι → K) (e : (Unit ⊕ (ι ⊕ (ι × ι))) → K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (P B H loss : ℝ) (hloss : 0 ≤ loss) (hP : 0 ≤ P) (hB : 1 ≤ B) (hH : 0 ≤ H)
    (hτ : ∀ φ : F →+* ℂ, ‖φ τ‖ ≤ H)
    (hU : ∀ (φ : F →+* ℂ) σ i, (∑ j, ‖φ (U σ i j)‖) ≤ H)
    (L : List (Matrix I I (MvPolynomial ι K))) (R : List (Matrix I I K))
    (t d L₁ N T : ℕ) (overhead : ℝ) (hN : 0 < N)
    (hf : (d : ℝ) * k * L₁ * Real.log N + (T : ℝ) * Real.log T ≤
      (loss - overhead) * Real.log 2)
    (hp : loss + (L.length + (t : ℝ) * (L.length + 1)) * (Real.log B / Real.log 2) ≤ 29 * P)
    (coupling : List.Forall₂ (fun A Q => ∀ i j, Q484.Tensor.localPair B
      (((N : ℝ) ^ (d * k * L₁) * (T.factorial : ℝ) * (2 : ℝ)^overhead) * (2 : ℝ)^(-30 * P))
      (A i j) (MvPolynomial.eval x (Q i j))) R L) :
    let entry : (Unit ⊕ (ι ⊕ (ι × ι))) → MvPolynomial ι F :=
      Sum.elim (fun _ => MvPolynomial.C τ) (Sum.elim
        (fun i => ∑ j, MvPolynomial.C (-U σ i j) * MvPolynomial.X j)
        (fun ij => MvPolynomial.C (U σ ij.1 ij.2)))
    (∀ j, Q484.Tensor.localPair 1 ((2 : ℝ)^(-30 * P)) (e j)
      (MvPolynomial.eval x (MvPolynomial.map ρ (entry j)))) →
    let Z := fun i => ∏ a : Fin k, entry (word i a)
    let D : Matrix I Unit (MvPolynomial ι K) := Matrix.of fun i _ => MvPolynomial.map ρ (Z i)
    let E : Matrix I Unit K := Matrix.of fun i _ => ∏ a : Fin k, e (word i a)
    (∀ (σ : F →+* ℂ) (y : ι → ℂ), (∀ a, ‖y a‖ ≤ 1) →
      ∀ i, ‖MvPolynomial.eval₂Hom σ y (Z i)‖ ≤ H ^ k) ∧
    (∀ i, ‖E i () - MvPolynomial.eval x (D i ())‖ ≤ (2 : ℝ)^(-30 * P)) ∧
    ∀ i : Fin t → I, ‖(∏ a, (R.prod * E) (i a) ()) -
      ∏ a, MvPolynomial.eval x ((L.prod * D) (i a) ())‖ ≤ (2 : ℝ)^(-P) := by
  obtain ⟨hc, budget⟩ := ft15PathFourier L t d k L₁ N T P B overhead loss hB hf hp
  have cost := (mul_le_mul_of_nonneg_right (ft15FourierCost d k L₁ N T hN)
    (by positivity : 0 ≤ (2 : ℝ)^overhead)).trans hc
  have err := mul_le_mul_of_nonneg_right cost (by positivity : 0 ≤ (2 : ℝ)^(-30 * P))
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_comm loss] at err
  refine ft15AffinePathActual τ U σ k word ρ x e ultra P B H loss hloss hP hB hH hτ hU L R ?_ t budget
  exact coupling.imp (fun _ _ h i j =>
    ⟨(h i j).1, (h i j).2.1, (h i j).2.2.trans err⟩)

end Q484.Tensor
