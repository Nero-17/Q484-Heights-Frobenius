import Mathlib

namespace Q484.Unnumbered20

theorem earlyN5EndpointLoss59 (s d₀ N k : ℕ) {Y : Type} [Fintype Y]
    (P R a B pathLoss : ℝ) (hp : 0 ≤ P) (hr : 2 ≤ R) (hl : 0 ≤ pathLoss)
    (output : Real.sqrt ((2 : ℝ)^s) * (2^s * (d₀ : ℝ)) ≤ (2 : ℝ) ^ (P * R ^ a))
    (dimension : (Fintype.card Y : ℝ) * (N : ℝ)^k ≤ (2 : ℝ) ^ (P * R ^ a))
    (endpoints : B^2 ≤ (2 : ℝ) ^ (P * R ^ a))
    (paths : pathLoss ≤ (2 : ℝ) ^ (P * R ^ a)) :
    Real.sqrt ((2 : ℝ)^s) * (2^s * (d₀ : ℝ)) *
      ((Fintype.card Y : ℝ) * (N : ℝ)^k * B^2) * pathLoss ≤
      (2 : ℝ) ^ (P * R ^ (a + 2)) := by
  have hh := mul_le_mul dimension endpoints (sq_nonneg B) (by positivity)
  have ho := mul_le_mul output hh (by positivity) (by positivity)
  refine (mul_le_mul ho paths hl (by positivity)).trans ?_
  have h0 : 0 < R := by linarith
  have hs := mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ R ^ 2 by nlinarith)
    (show 0 ≤ P * R ^ a by positivity)
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Real.rpow_add h0, Real.rpow_two]
  linarith

end Q484.Unnumbered20
