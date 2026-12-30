import Mathlib

namespace Q484.Crystal

theorem n22ErrorJoin (fixed : ∀ (K : Type) [Field K] [NumberField K]
    (err c : NumberField.FinitePlace K → ℝ) (C : ℝ)
    (s : Finset (NumberField.FinitePlace K))
    (outside : ∀ w, w ∉ s → err w ≤ 0 ∧ c w ≤ 1),
    ∃ b : Kˣ, ∀ w : NumberField.FinitePlace K, ∀ n : ℝ,
      err w + (C / 2) * Real.log (max 1 (c w)) + (2 * C) * Real.log (n⁻¹) ≤
        max 0 (Real.log (w (b : K))) + (2 * C) * (-Real.log n))
    (join : ∀ (K : Type) [Field K] [NumberField K]
    (J : Type) [Fintype J] (b : J → Kˣ) (C : ℝ) (I : ℕ → Type)
    (x : (N : ℕ) → NumberField.FinitePlace K → I N → Fin 3 → ℝ)
    (bound : ∀ N, 0 < N → ∀ w i j, x N w i j ≤
      (∑ t, max 0 (Real.log (w (b t : K)))) + C * (-Real.log (w (N : K)))),
    ∃ M k : ℕ, 0 < M ∧ ∀ N, 0 < N → ∀ w,
      (∀ i j, x N w i j ≤ -Real.log (w ((M*N^k : ℕ) : K))) ∧
      ∀ D : ℕ, ∀ a : Fin D → I N × Fin 3,
        (∑ r, x N w (a r).1 (a r).2) ≤ -Real.log (w (((M*N^k)^D : ℕ) : K)))
    (K : Type) [Field K] [NumberField K] (err c : NumberField.FinitePlace K → ℝ)
    (C : ℝ) (s : Finset (NumberField.FinitePlace K))
    (outside : ∀ w, w ∉ s → err w ≤ 0 ∧ c w ≤ 1)
    (I : ℕ → Type) (x : (N : ℕ) → NumberField.FinitePlace K → I N → Fin 3 → ℝ)
    (row : ∀ N, 0 < N → ∀ w i j, x N w i j ≤
      err w + (C / 2) * Real.log (max 1 (c w)) + (2 * C) * Real.log ((w (N : K))⁻¹)) :
    ∃ M k : ℕ, 0 < M ∧ ∀ N, 0 < N → ∀ w,
      (∀ i j, x N w i j ≤ -Real.log (w ((M*N^k : ℕ) : K))) ∧
      ∀ D : ℕ, ∀ a : Fin D → I N × Fin 3,
        (∑ r, x N w (a r).1 (a r).2) ≤ -Real.log (w (((M*N^k)^D : ℕ) : K)) := by
  obtain ⟨b, hb⟩ := fixed K err c C s outside
  refine join K Unit (fun _ => b) (2 * C) I x ?_
  intro N hN w i j
  simpa using (row N hN w i j).trans (hb w (w (N : K)))

end Q484.Crystal
