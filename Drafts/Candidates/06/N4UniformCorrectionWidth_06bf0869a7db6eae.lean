import Mathlib

open Filter

theorem Q484.TraceFull.n4UniformCorrectionWidth :
∀ (U : ℕ → ℕ) (Node : ℕ → Type) (m s : ℕ → ℕ)
  (A I H : ∀ j, Node j → ℕ)
  (change : ∀ j, ∀ z : Node j, ℕ → Fin 2 →
    Matrix (Fin (A j z) × (Fin (I j z) × Fin (H j z)))
      (Fin (A j z) × (Fin (I j z) × Fin (H j z))) ℂ),
  (∀ᶠ j in Filter.atTop, ∀ z : Node j, 0 < A j z ∧ 0 < I j z ∧ 0 < H j z) →
  (∀ c : ℕ, 0 < c → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in Filter.atTop,
    ∀ z : Node j, ∀ k, k < m j * s j → ∀ b,
      ((change j z k b).rank : ℝ) / ((A j z : ℝ) * I j z * H j z) ≤
        ε * ((U j : ℝ)^c)⁻¹) →
  ∀ᶠ j in Filter.atTop, ∀ z : Node j,
    let ρ := ⌊(A j z : ℝ) * I j z * H j z * ((U j : ℝ)^500)⁻¹⌋₊
    (∀ k, k < m j * s j → ∀ b, (change j z k b).rank ≤ ρ) ∧
    (ρ : ℝ) / ((A j z : ℝ) * I j z * H j z) ≤ ((U j : ℝ)^500)⁻¹ := by
  intro U Node m s A I H change hpos hsmall
  filter_upwards [hpos, hsmall 500 (by norm_num) 1 zero_lt_one] with j hj hbound
  intro z
  obtain ⟨ha, hi, hh⟩ := hj z
  have hdim : 0 < (A j z : ℝ) * I j z * H j z := by positivity
  dsimp only
  constructor
  · intro k hk b
    have h := hbound z k hk b
    rw [one_mul] at h
    apply Nat.le_floor
    exact ((div_le_iff₀ hdim).mp h).trans_eq (mul_comm _ _)
  · apply (div_le_iff₀ hdim).mpr
    rw [mul_comm (((U j : ℝ)^500)⁻¹)]
    exact Nat.floor_le (by positivity)
