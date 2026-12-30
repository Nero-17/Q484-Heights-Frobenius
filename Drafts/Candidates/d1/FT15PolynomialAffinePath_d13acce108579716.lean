import FT15AffinePathActual

namespace Q484.Tensor

theorem ft15PolynomialAffinePath : (∀ {ι S I K : Type} [Fintype ι] [NormedField K]
    (w : List S) (Q : S → Matrix I I (MvPolynomial ι K))
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (x y : ι → K) (B P loss : ℝ), 1 ≤ B →
    (∀ i, ‖x i‖ ≤ B) → (∀ i, ‖y i‖ ≤ B) →
    (∀ i, ‖y i - x i‖ ≤ (2 : ℝ) ^ (-30 * P)) →
    (∀ s ∈ w, ∀ i j, ‖MvPolynomial.eval x (Q s i j)‖ ≤ B) →
    (∀ s ∈ w, ∀ i j, ‖MvPolynomial.eval y (Q s i j)‖ ≤ B) →
    (∀ s ∈ w, ∀ i j, ∀ d ∈ (Q s i j).support,
      ‖(Q s i j).coeff d‖ * B ^ (∑ a, d a) ≤ (2 : ℝ) ^ loss) →
    List.Forall₂ (fun A R => ∀ i j, Q484.Tensor.localPair B
      ((2 : ℝ) ^ (-30 * P + loss)) (A i j) (MvPolynomial.eval x (R i j)))
      (w.map (fun s => Matrix.of fun i j => MvPolynomial.eval y (Q s i j))) (w.map Q)) →
∀ {ι S I K F : Type} [Fintype ι] [DecidableEq ι]
    [Fintype I] [DecidableEq I] [NormedField K] [Field F]
    (τ : F) (U : S → Matrix ι ι F) (σ : S) (k : ℕ) (word : I → Fin k → (Unit ⊕ (ι ⊕ (ι × ι))))
    (ρ : F →+* K) (x : ι → K) (e : (Unit ⊕ (ι ⊕ (ι × ι))) → K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (P B H loss : ℝ) (hloss : 0 ≤ loss) (hP : 0 ≤ P) (hB : 1 ≤ B) (hH : 0 ≤ H)
    (hτ : ∀ φ : F →+* ℂ, ‖φ τ‖ ≤ H)
    (hU : ∀ (φ : F →+* ℂ) σ i, (∑ j, ‖φ (U σ i j)‖) ≤ H)
    (w : List S) (Q : S → Matrix I I (MvPolynomial ι K)) (y : ι → K) (t : ℕ),
    (∀ i, ‖x i‖ ≤ B) → (∀ i, ‖y i‖ ≤ B) →
    (∀ i, ‖y i - x i‖ ≤ (2 : ℝ) ^ (-30 * P)) →
    (∀ s ∈ w, ∀ i j, ‖MvPolynomial.eval x (Q s i j)‖ ≤ B) →
    (∀ s ∈ w, ∀ i j, ‖MvPolynomial.eval y (Q s i j)‖ ≤ B) →
    (∀ s ∈ w, ∀ i j, ∀ d ∈ (Q s i j).support,
      ‖(Q s i j).coeff d‖ * B ^ (∑ a, d a) ≤ (2 : ℝ) ^ loss) →
    B ^ w.length * (B ^ (w.length + 1)) ^ t ≤ (2 : ℝ) ^ (29 * P - loss) →
    let L := w.map Q
    let R := w.map (fun s => Matrix.of fun i j => MvPolynomial.eval y (Q s i j))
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
  intro coupling ι S I K F instι decι instI decI instK instF τ U σ k word ρ x e ultra
    P B H loss hloss hP hB hH hτ hU w Q y t hx hy hdiff hQx hQy hcoeff budget
  exact ft15AffinePathActual τ U σ k word ρ x e ultra P B H loss hloss hP hB hH hτ hU
    (w.map Q) (w.map (fun s => Matrix.of fun i j => MvPolynomial.eval y (Q s i j)))
    (coupling w Q ultra x y B P loss hB hx hy hdiff hQx hQy hcoeff) t
    (by simpa only [List.length_map] using budget)

end Q484.Tensor
