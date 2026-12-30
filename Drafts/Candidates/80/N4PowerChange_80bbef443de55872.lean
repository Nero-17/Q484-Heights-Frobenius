import Q484.MixedFull.RestoreBox
import Q484.Spectral.GaugeChain

open Filter

theorem Q484.TraceFull.n4PowerChange :
∀ (absorb : ∀ M : ℕ → ℕ, Tendsto M atTop atTop → ∀ C : ℝ, ∀ d : ℕ,
  ∀ᶠ j in atTop, ∀ x : ℝ, Real.logb 2 (max 1 x) ≤ C * (M j : ℝ)^d → x ≤ (2:ℝ)^(M j^(d+1))),
∀ M : ℕ → ℕ, Tendsto M atTop atTop → ∀ C : ℝ, ∀ d : ℕ,
∀ᶠ j in atTop, ∀ (X : Type) [Fintype X] [DecidableEq X] (s ρ : ℕ)
  (change : ℕ → Fin 2 → Matrix X X ℂ),
  (∀ i < s, ∀ b, (change i b).rank ≤ ρ) →
  (∀ i < s, ∀ b, Real.logb 2 (max 1 ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (change i b)‖) ≤ C * (M j : ℝ)^d) →
  ∃ padded : ℕ → Fin 2 → Matrix X X ℂ,
    (∀ i < s, ∀ b, padded i b = change i b) ∧
    (∀ i, s ≤ i → ∀ b, padded i b = 0) ∧
    (∀ i b, (padded i b).rank ≤ ρ) ∧
    (∀ i b x y, ‖padded i b x y‖ ≤ (2:ℝ)^(M j^(d+1))) ∧
    ∀ (blocks : ℕ → Matrix X X ℂ) (letter : ℕ → Fin 2),
      Q484.Spectral.gaugeProduct (fun i => blocks i + padded i (letter i)) s =
      Q484.Spectral.gaugeProduct (fun i => blocks i + change i (letter i)) s := by
  intro absorb M hM C d
  filter_upwards [absorb M hM C d] with j hj
  intro X _ _ s ρ change hrank hnorm
  let padded : ℕ → Fin 2 → Matrix X X ℂ :=
    fun i b => if i < s then change i b else 0
  have hp : ∀ i < s, ∀ b, padded i b = change i b := by
    intro i hi b
    exact if_pos hi
  have hz : ∀ i, s ≤ i → ∀ b, padded i b = 0 := by
    intro i hi b
    exact if_neg (Nat.not_lt.mpr hi)
  refine ⟨padded, hp, hz, ?_, ?_, ?_⟩
  · intro i b
    by_cases hi : i < s
    · rw [hp i hi b]
      exact hrank i hi b
    · rw [hz i (Nat.le_of_not_lt hi) b, Matrix.rank_zero]
      exact Nat.zero_le _
  · intro i b x y
    by_cases hi : i < s
    · rw [hp i hi b]
      exact (Q484.Mixed.operator_entry (change i b) x y).trans (hj _ (hnorm i hi b))
    · rw [hz i (Nat.le_of_not_lt hi) b, Matrix.zero_apply, norm_zero]
      positivity
  · intro blocks letter
    have agree : ∀ n : ℕ, n ≤ s →
        Q484.Spectral.gaugeProduct (fun i => blocks i + padded i (letter i)) n =
        Q484.Spectral.gaugeProduct (fun i => blocks i + change i (letter i)) n := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        have hn' : n < s := hn
        rw [Q484.Spectral.gaugeProduct, Q484.Spectral.gaugeProduct,
          hp n hn' (letter n), ih (Nat.le_of_lt hn')]
    exact agree s le_rfl
