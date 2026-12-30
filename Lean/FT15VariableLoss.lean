import Q484.Tensor.LocalPath
import Q484.Tensor.PoweredGrid

namespace Q484.Tensor

theorem ft15VariableLoss {ι J I K F : Type} [Fintype ι] [DecidableEq ι]
    [Fintype I] [DecidableEq I] [NormedField K] [Field F]
    (entry : J → MvPolynomial ι F) (k : ℕ) (word : I → Fin k → J)
    (ρ : F →+* K) (x : ι → K) (e : J → K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (P B H loss : ℝ) (hloss : 0 ≤ loss) (hP : 0 ≤ P) (hB : 1 ≤ B) (hH : 0 ≤ H)
    (arch : ∀ (σ : F →+* ℂ) (y : ι → ℂ) (j : J), (∀ i, ‖y i‖ ≤ 1) →
      ‖MvPolynomial.eval₂Hom σ y (entry j)‖ ≤ H)
    (pair : ∀ j, Q484.Tensor.localPair 1 ((2 : ℝ)^(-30 * P)) (e j)
      (MvPolynomial.eval x (MvPolynomial.map ρ (entry j))))
    (L : List (Matrix I I (MvPolynomial ι K))) (R : List (Matrix I I K))
    (coupling : List.Forall₂ (fun A Q => ∀ i j, Q484.Tensor.localPair B
      ((2 : ℝ)^(-30 * P + loss)) (A i j) (MvPolynomial.eval x (Q i j))) R L)
    (t : ℕ) (budget : B ^ L.length * (B ^ (L.length + 1)) ^ t ≤ (2 : ℝ)^(29 * P - loss)) :
    let Z := fun i => ∏ a : Fin k, entry (word i a)
    let D : Matrix I Unit (MvPolynomial ι K) := Matrix.of fun i _ => MvPolynomial.map ρ (Z i)
    let E : Matrix I Unit K := Matrix.of fun i _ => ∏ a : Fin k, e (word i a)
    (∀ (σ : F →+* ℂ) (y : ι → ℂ), (∀ a, ‖y a‖ ≤ 1) →
      ∀ i, ‖MvPolynomial.eval₂Hom σ y (Z i)‖ ≤ H ^ k) ∧
    (∀ i, ‖E i () - MvPolynomial.eval x (D i ())‖ ≤ (2 : ℝ)^(-30 * P)) ∧
    ∀ i : Fin t → I, ‖(∏ a, (R.prod * E) (i a) ()) -
      ∏ a, MvPolynomial.eval x ((L.prod * D) (i a) ())‖ ≤ (2 : ℝ)^(-P) := by
  intro Z D E
  have hd : 0 ≤ (2 : ℝ)^(-30 * P) := by positivity
  have endpair : ∀ i j, localPair B ((2 : ℝ)^(-30 * P)) (E i j)
      (MvPolynomial.eval x (D i j)) := by
    intro i j
    simp only [E,D,Z,Matrix.of_apply,map_prod]
    constructor
    · rw [norm_prod]
      exact le_trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun a _ => (pair (word i a)).1)) hB
    constructor
    · rw [norm_prod]
      exact le_trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun a _ => (pair (word i a)).2.1)) hB
    · simpa only [one_pow,mul_one] using
        conjugate_path_error ultra Finset.univ (fun a => e (word i a))
          (fun a => MvPolynomial.eval x (MvPolynomial.map ρ (entry (word i a))))
          (le_refl (1 : ℝ)) hd (fun a _ => (pair (word i a)).1)
          (fun a _ => (pair (word i a)).2.1) (fun a _ => (pair (word i a)).2.2)
  refine ⟨?_,fun i => (endpair i ()).2.2,?_⟩
  · intro σ y hy i
    simp only [Z,map_prod,norm_prod]
    simpa using (Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ : Fin k => H)
      (fun a _ => norm_nonneg (MvPolynomial.eval₂Hom σ y (entry (word i a))))
      (fun a _ => arch σ y (word i a) hy))
  · intro i
    have hδ : 0 ≤ (2 : ℝ)^(-30 * P + loss) := by positivity
    have hmono : (2 : ℝ)^(-30 * P) ≤ (2 : ℝ)^(-30 * P + loss) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_add_of_nonneg_right hloss)
    have path := localPathBounds ultra L D R E x (zero_le_one.trans hB) hδ coupling
      (fun r c => ⟨(endpair r c).1, (endpair r c).2.1, (endpair r c).2.2.trans hmono⟩)
    have err := conjugate_path_error ultra Finset.univ
      (fun a => (R.prod * E) (i a) ()) (fun a => MvPolynomial.eval x ((L.prod * D) (i a) ()))
      (one_le_pow₀ hB) (mul_nonneg hδ (pow_nonneg (zero_le_one.trans hB) L.length))
      (fun a _ => (path (i a) ()).1) (fun a _ => (path (i a) ()).2.1)
      (fun a _ => (path (i a) ()).2.2)
    rw [Finset.card_univ,Fintype.card_fin,mul_assoc] at err
    refine err.trans ((mul_le_mul_of_nonneg_left budget hδ).trans ?_)
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),show -30 * P + loss + (29 * P - loss) = -P by ring]

#print axioms ft15VariableLoss
end Q484.Tensor
