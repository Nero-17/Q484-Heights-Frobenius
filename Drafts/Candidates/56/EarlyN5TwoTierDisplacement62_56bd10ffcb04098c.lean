import Mathlib

namespace Q484.Unnumbered20

theorem earlyN5TwoTierDisplacement62 (m w b : ℕ) (hm : 2 ≤ m)
    (hw : (w : ℝ) * Real.sqrt b ≤ m) (P R : ℝ) (hp : 1 ≤ P) (hr : 2 ≤ R)
    (distance displacement : ℝ)
    (hd : displacement ≤ distance + (w : ℝ) * Real.sqrt b * m * (2 : ℝ) ^ (-(2 * (m : ℝ) ^ 3)))
    (perturb : 2 ≤ m → (w : ℝ) * Real.sqrt b ≤ m → ∀ p r t : ℝ, p * r ^ t ≤ (m : ℝ) ^ 3 →
      (w : ℝ) * Real.sqrt b * m * (2 : ℝ) ^ (-(2 * (m : ℝ) ^ 3)) ≤
        (2 : ℝ) ^ (-(p * r ^ t))) :
    let delta := (w : ℝ) * Real.sqrt b * m * (2 : ℝ) ^ (-(2 * (m : ℝ) ^ 3))
    (P * R ≤ (m : ℝ)^3 → distance ≤ (2 : ℝ)^(-2*P) →
      delta ≤ (2 : ℝ)^(-2*P) ∧
      displacement + (2 : ℝ)^(-(P*R)) ≤ distance + delta + (2 : ℝ)^(-(P*R))) ∧
    (∀ T : ℝ, P * R ^ T ≤ (m : ℝ)^3 → distance ≤ (2 : ℝ)^(-(P*R^T)) →
      delta ≤ (2 : ℝ)^(-(P*R^T)) ∧
      displacement + (2 : ℝ)^(-(P*R^T)) ≤ 3 * (2 : ℝ)^(-(P*R^T))) := by
  intro delta
  change displacement ≤ distance + delta at hd
  constructor
  · intro h _
    have he := perturb hm hw P R 1 (by simpa only [Real.rpow_one] using h)
    rw [Real.rpow_one] at he
    refine ⟨he.trans ?_, by linarith⟩
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  · intro T h hs
    have he : delta ≤ (2 : ℝ)^(-(P*R^T)) := perturb hm hw P R T h
    exact ⟨he, by linarith⟩

end Q484.Unnumbered20
