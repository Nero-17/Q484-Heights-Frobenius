import EarlyN5GridDepth45
import Q484.Scales.Dyadic

namespace Q484.Unnumbered20

theorem earlyN5ActualDepth46 (m k b L : ℕ) :
    Q484.Scales.gridS k m =
      Nat.log 2 ⌊((m^k : ℕ) : ℝ) / Q484.Scales.smoothR m ^ 20⌋₊ ∧
    (Nonempty (Fin (b * L^k * Q484.Scales.gridS k m) × Bool) ↔
      0 < b * L^k ∧ 2 * Q484.Scales.smoothR m ^ 20 ≤ (m : ℝ)^k) := by
  have hr := Q484.Scales.smoothR_pos m
  have h := earlyN5GridDepth45 ((m : ℝ)^k / Q484.Scales.smoothR m ^ 20) (b * L^k)
  have e := h.2.1 (by positivity)
  unfold Q484.Scales.gridS
  rw [Nat.cast_pow, e]
  exact ⟨rfl, by rw [h.2.2.2, le_div_iff₀ (pow_pos hr 20)]⟩

end Q484.Unnumbered20
