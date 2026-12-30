import Mathlib

namespace Q484.Tensor

theorem ft15MixedStationResidual : ∀ (m P loss : ℝ) (r n t : ℕ), 0 ≤ m → 0 ≤ P → 0 ≤ loss →
  loss + m * ((r : ℝ) + 2) * ((n : ℝ) + (n + 1 : ℝ) * t + 1) ≤ 29 * P →
  let M := (2 : ℝ) ^ m
  let ε := (2 : ℝ) ^ (-30 * P + loss)
  let B := M * M ^ (r + 1)
  (2 : ℝ) ^ (-40 * P) ≤ ε ∧ ε ≤ M ∧
  M * (ε * M ^ r) * B ^ n * (B ^ (n + 1)) ^ t ≤ (2 : ℝ) ^ (-P) := by
  intro m P loss r n t hm hp hl budget M ε B
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hcost : 0 ≤ m * ((r : ℝ) + 2) * ((n : ℝ) + (n + 1 : ℝ) * t + 1) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold ε
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [hp, hl]
  · unfold ε M
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [hp, hm, hcost, budget]
  · have pow2 (x : ℝ) (k : ℕ) : ((2 : ℝ)^x)^k = (2 : ℝ)^(x*k) := by
      rw [Real.rpow_mul h2.le, Real.rpow_natCast]
    unfold B M ε
    rw [pow2, pow2, ← Real.rpow_add h2, ← Real.rpow_add h2,
      ← Real.rpow_add h2, pow2, pow2, pow2, ← Real.rpow_add h2, ← Real.rpow_add h2]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith only [hm, budget]

end Q484.Tensor
