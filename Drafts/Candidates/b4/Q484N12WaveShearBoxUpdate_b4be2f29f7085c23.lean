import Q484.Tensor.Rank

theorem Q484.Mixed.n12WaveShearBoxUpdate :
∀ {A₀ I₀ : Type} [Fintype A₀] [DecidableEq A₀] [Fintype I₀] [DecidableEq I₀]
    (left corrected err : Matrix A₀ A₀ ℂ)
    (basis : Matrix A₀ I₀ ℂ) (inv : Matrix I₀ A₀ ℂ) (B Z : Matrix I₀ I₀ ℂ)
    (R : ℝ) (a a₁ loss : ℕ),
    inv * (left - err) * basis = B + Z →
    Z.rank * ⌊R⌋₊ ^ 31 ≤ a * Fintype.card A₀ →
    (corrected - left).rank ≤ loss →
    loss * ⌊R⌋₊ ^ 31 ≤ a₁ * Fintype.card A₀ →
    inv * (corrected - err) * basis = B + (Z + inv * (corrected - left) * basis) ∧
    (Z + inv * (corrected - left) * basis).rank * ⌊R⌋₊ ^ 31 ≤
      (a + a₁) * Fintype.card A₀ := by
  intro A₀ I₀ _ _ _ _ left corrected err basis inv B Z R a a₁ loss he hZ hdiff hloss
  constructor
  · have h : corrected - err = (left - err) + (corrected - left) := by abel
    rw [h, Matrix.mul_add, Matrix.add_mul, he, add_assoc]
  · have hr : (inv * (corrected - left) * basis).rank ≤ loss :=
      (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hdiff)
    have hsum := (Q484.Tensor.rankSumBound Z (inv * (corrected - left) * basis)).trans
      (Nat.add_le_add_left hr Z.rank)
    refine (Nat.mul_le_mul_right (⌊R⌋₊ ^ 31) hsum).trans ?_
    rw [Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add hZ hloss
