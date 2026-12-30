import JActualNative17HPDeriv
open MvPolynomial Q484.Native1421
noncomputable section
noncomputable def expectedhpZ := fun {K : Type} [Field K] (g₂ : K) => ((X 1 : MvPolynomial (Fin 3) K) • pderiv 0 + (6 * X 0 ^ 2 - C (g₂ / 2) : MvPolynomial (Fin 3) K) • pderiv 1 + (X 0 : MvPolynomial (Fin 3) K) • pderiv 2 : Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K))
noncomputable def expectedhpXDeriv := fun {K : Type} [Field K] (g₂ : K) (n : ℕ) => Nat.rec (motive := fun _ => MvPolynomial (Fin 3) K) (X 0) (fun _ t => Q484.Native1421.hpZ g₂ t) n
example {K : Type} [Field K] (g₂ : K) : hpZ g₂ = expectedhpZ g₂ := by rfl
theorem hpCheckWitness {K : Type} [Field K] (g₂ : K) (n : ℕ) : hpXDeriv g₂ n = expectedhpXDeriv g₂ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [hpXDeriv, ih]; rfl
#print axioms hpCheckWitness
