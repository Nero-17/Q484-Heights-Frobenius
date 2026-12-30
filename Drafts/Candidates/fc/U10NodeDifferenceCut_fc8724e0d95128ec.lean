import Q484.Tensor.Rank

open scoped Classical
set_option maxHeartbeats 2000000

theorem Q484.Mixed.u10NodeDifferenceCut :
  ∀ {X I Cell : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    (price : ∀ {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    (inv : Matrix I X ℂ) (basis : Matrix X I ℂ) (A err : Matrix X X ℂ)
    (B Z : Matrix I I ℂ) (U V H ε W : ℝ),
    0 ≤ U → 0 ≤ V → 0 ≤ H → 0 ≤ ε → 0 ≤ W →
    inv * (A - err) * basis = B + Z →
    (∀ i x, ‖inv i x‖ ≤ U) →
    (∀ x j, ‖basis x j‖ ≤ V) →
    (∀ x y, ‖A x y‖ ≤ H) →
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε →
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W →
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Z‖ ≤
      (Fintype.card I : ℝ) * ((Fintype.card X : ℝ)^2 * U * (H + ε) * V + W))
    (left replacement : Matrix X X ℂ) (basis : Matrix X I ℂ)
    (cell : I → Cell) (R K a loss : ℕ) (ε W : ℝ),
    (replacement - left).rank ≤ loss →
    loss * R^31 ≤ a * Fintype.card X →
    (∃ (inv : Matrix I X ℂ) (err : Matrix X X ℂ) (B Z : Matrix I I ℂ),
      inv * basis = 1 ∧
      inv * (left - err) * basis = B + Z ∧
      (∀ i j, cell i ≠ cell j → B i j = 0) ∧
      Z.rank * R^31 ≤ K * Fintype.card X ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W) →
    ∃ (inv : Matrix I X ℂ) (err : Matrix X X ℂ) (B Z : Matrix I I ℂ),
      let corrected := Z + inv * (replacement - left) * basis
      inv * basis = 1 ∧
      inv * (left - err) * basis = B + Z ∧
      Z.rank * R^31 ≤ K * Fintype.card X ∧
      inv * (replacement - err) * basis = B + corrected ∧
      (∀ i j, cell i ≠ cell j → B i j = 0) ∧
      corrected.rank * R^31 ≤ (K+a) * Fintype.card X ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W ∧
      ∀ P T H : ℝ, 0 ≤ P → 0 ≤ T → 0 ≤ H →
        (∀ i y, ‖inv i y‖ ≤ P) → (∀ y j, ‖basis y j‖ ≤ T) →
        (∀ y z, ‖replacement y z‖ ≤ H) →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) corrected‖ ≤
          (Fintype.card I : ℝ) * ((Fintype.card X : ℝ)^2 * P * (H + ε) * T + W) := by
  intro X I Cell _ _ _ _ price left replacement basis cell R K a loss ε W hdiff hbudget box
  obtain ⟨inv, err, B, Z, hinv, cut, diag, hz, small, bound⟩ := box
  refine ⟨inv, err, B, Z, ?_⟩
  intro corrected
  have eq : inv * (replacement - err) * basis = B + corrected := by
    rw [show replacement - err = (left - err) + (replacement - left) by abel,
      Matrix.mul_add, Matrix.add_mul, cut, add_assoc]
  refine ⟨hinv, cut, hz, eq, diag, ?_, small, bound, ?_⟩
  · have hterm : (inv * (replacement - left) * basis).rank ≤ loss :=
      (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hdiff)
    have hr : corrected.rank ≤ Z.rank + loss :=
      (Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add le_rfl hterm)
    refine (Nat.mul_le_mul_right (R^31) hr).trans ?_
    rw [Nat.add_mul, Nat.add_mul K a]
    exact Nat.add_le_add hz hbudget
  · intro P T H hp ht hh hi hb ha
    exact price inv basis replacement err B corrected P T H ε W hp ht hh
      ((norm_nonneg _).trans small) ((norm_nonneg _).trans bound)
      eq hi hb ha small bound
