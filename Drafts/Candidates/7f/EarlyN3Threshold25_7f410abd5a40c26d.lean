import N3GridVariableCompletion

namespace Q484.Unnumbered20
open Q484.Scales Q484.Smooth

/-- Freeze the finite family after fixing H. The grid exponent precedes all
model data. Every restriction may use the very same labelled sets. -/
theorem earlyN3Threshold25 (powers : Finset ℝ) :
    ∃ cGrid : ℝ, ∀ E ∈ powers, E + 1 ≤ cGrid ∧
      ∀ {P V : Type} (places : Finset P) (G : P → V → Finset ℤ)
        (a : ℝ) (s d : ℕ) (scale radius height : ℝ) (degree : ℕ),
        scale = precision a s d → radius = smoothR s →
        0 ≤ scale → 1 ≤ radius →
        height ≤ scale * smoothR s ^ E →
        (degree : ℝ) ≤ scale * radius ^ E →
        (∀ v ∈ places, ∀ z, scale * radius ^ cGrid < ((G v z).card : ℝ)) →
        scale = precision a s d ∧ radius = smoothR s ∧
        height ≤ scale * smoothR s ^ E ∧
        (degree : ℝ) ≤ scale * radius ^ E ∧
        (∀ v ∈ places, ∀ z, scale * radius ^ (E + 1) < ((G v z).card : ℝ)) ∧
        (∀ v ∈ places, ∀ z, ⌊scale * radius ^ cGrid⌋₊ + 1 ≤ (G v z).card) := by
  obtain ⟨upper, hupper⟩ := powers.finite_toSet.bddAbove
  refine ⟨upper + 1, ?_⟩
  intro E hE
  have bound : E + 1 ≤ upper + 1 := by have h : E ≤ upper := hupper hE; linarith
  refine ⟨bound, ?_⟩
  intro P V places G a s d scale radius height degree hs hr hscale hradius hh hd large
  refine ⟨hs, hr, hh, hd, ?_, ?_⟩
  · intro v hv z
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hradius bound) hscale)
      (large v hv z)
  · intro v hv z
    have hnonneg : 0 ≤ scale * radius ^ (upper + 1) :=
      mul_nonneg hscale (Real.rpow_nonneg (by linarith) _)
    exact Nat.succ_le_of_lt ((Nat.floor_lt hnonneg).mpr (large v hv z))

end Q484.Unnumbered20
