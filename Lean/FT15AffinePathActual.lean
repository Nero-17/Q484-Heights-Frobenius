import FT15AffineEntryNorm
import FT15VariableLoss

namespace Q484.Tensor

theorem ft15AffinePathActual {ι S I K F : Type} [Fintype ι] [DecidableEq ι]
    [Fintype I] [DecidableEq I] [NormedField K] [Field F]
    (τ : F) (U : S → Matrix ι ι F) (σ : S) (k : ℕ) (word : I → Fin k → (Unit ⊕ (ι ⊕ (ι × ι))))
    (ρ : F →+* K) (x : ι → K) (e : (Unit ⊕ (ι ⊕ (ι × ι))) → K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (P B H loss : ℝ) (hloss : 0 ≤ loss) (hP : 0 ≤ P) (hB : 1 ≤ B) (hH : 0 ≤ H)
    (hτ : ∀ φ : F →+* ℂ, ‖φ τ‖ ≤ H)
    (hU : ∀ (φ : F →+* ℂ) σ i, (∑ j, ‖φ (U σ i j)‖) ≤ H)
    (L : List (Matrix I I (MvPolynomial ι K))) (R : List (Matrix I I K))
    (coupling : List.Forall₂ (fun A Q => ∀ i j, Q484.Tensor.localPair B
      ((2 : ℝ)^(-30 * P + loss)) (A i j) (MvPolynomial.eval x (Q i j))) R L)
    (t : ℕ) (budget : B ^ L.length * (B ^ (L.length + 1)) ^ t ≤ (2 : ℝ)^(29 * P - loss)) :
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
  intro entry pair
  exact Q484.Tensor.ft15VariableLoss entry k word ρ x e ultra P B H loss hloss hP hB hH
    (Q484.Quant.ft15AffineEntryNorm τ U H hτ hU σ) pair L R coupling t budget

end Q484.Tensor
