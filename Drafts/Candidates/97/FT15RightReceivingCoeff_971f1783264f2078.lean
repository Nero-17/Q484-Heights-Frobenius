import Mathlib

namespace Q484.Tensor
open scoped NumberField

theorem ft15RightReceivingCoeff :
∀ {S Z I J F K : Type} [DecidableEq Z] [Fintype J] [Field F] [NumberField F] [NormedField K]
    (w : List S) (A : S → Z → Matrix I I (MvPolynomial J F)) (ρ : F →+* K)
    (n D : ℕ) (C M : ℝ),
    (∀ s ∈ w, ∀ z i j, ∃ R : MvPolynomial J (𝓞 F),
      MvPolynomial.C (n : F) * A s z i j = MvPolynomial.map (algebraMap (𝓞 F) F) R) →
    (∀ s ∈ w, ∀ z i j, (A s z i j).totalDegree ≤ D) →
    (∀ s ∈ w, ∀ z i j, ∀ b ∈ (A s z i j).support,
      ‖ρ ((A s z i j).coeff b)‖ * M ^ (∑ a, b a) ≤ C) →
    let Q := fun s => (Matrix.blockDiagonal (A s)).submatrix
      (Prod.swap : Z × I → I × Z) (Prod.swap : Z × I → I × Z)
    (∀ s ∈ w, ∀ i j, ∃ R : MvPolynomial J (𝓞 F),
      MvPolynomial.map (algebraMap (𝓞 F) F) R = MvPolynomial.C (n : F) * Q s i j) ∧
    (∀ s ∈ w, ∀ i j, (MvPolynomial.map ρ (Q s i j)).totalDegree ≤ D) ∧
    (∀ s ∈ w, ∀ i j, ∀ b ∈ (MvPolynomial.map ρ (Q s i j)).support,
      ‖(MvPolynomial.map ρ (Q s i j)).coeff b‖ * M ^ (∑ a, b a) ≤ C) := by
  intro S Z I J F K _ _ _ _ _ w A ρ n D C M hclear hdegree hcoeff Q
  refine ⟨?_, ?_, ?_⟩
  · intro s hs i j
    simp only [Q, Matrix.submatrix_apply, Matrix.blockDiagonal_apply,
      Prod.fst_swap, Prod.snd_swap]
    split
    · obtain ⟨R, hR⟩ := hclear s hs i.1 i.2 j.2
      exact ⟨R, hR.symm⟩
    · exact ⟨0, by simp⟩
  · intro s hs i j
    simp only [Q, Matrix.submatrix_apply, Matrix.blockDiagonal_apply,
      Prod.fst_swap, Prod.snd_swap]
    split
    · simpa only [MvPolynomial.totalDegree,
        MvPolynomial.support_map_of_injective _ ρ.injective] using hdegree s hs i.1 i.2 j.2
    · simp
  · intro s hs i j
    simp only [Q, Matrix.submatrix_apply, Matrix.blockDiagonal_apply,
      Prod.fst_swap, Prod.snd_swap]
    split
    · intro b hb
      rw [MvPolynomial.support_map_of_injective _ ρ.injective] at hb
      rw [MvPolynomial.coeff_map]
      exact hcoeff s hs i.1 i.2 j.2 b hb
    · simp

end Q484.Tensor
