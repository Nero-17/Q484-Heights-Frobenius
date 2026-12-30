import Mathlib

open Filter Topology
namespace Q484.Main

theorem atlasN7UniformDenominator : ∀ {K ι T U : Type} [NormedField K] [IsUltrametricDist K] [Norm U]
    (p : ℕ) (i : ι) (X : T → ι → K) (Z : T → U → ι → K)
    (c C r₀ : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (hr : 0 < r₀)
    (hp : 0 < ‖(p : K)‖) (hp1 : ‖(p : K)‖ < 1)
    (sep : ∀ t, c ≤ ‖X t i‖) (normX : ∀ t j, ‖X t j‖ ≤ 1)
    (unitZ : ∀ t u, ‖u‖ ≤ r₀ → ∃ j, ‖Z t u j‖ = 1)
    (bound : ∀ t u, ‖u‖ ≤ r₀ → ∀ j, ‖X t i * Z t u j - X t j * Z t u i‖ ≤ C * ‖u‖)
    (crossLower : ∀ (x z : ι → K) (a b : ι) {d : ℝ}, 0 < d → d ≤ ‖x a‖ → ‖z b‖ = 1 → ‖x b‖ ≤ 1 → ‖x a * z b - x b * z a‖ < d → d ≤ ‖z a‖),
    ∃ n : ℕ, 0 < ‖(p : K)‖ ^ n ∧ ‖(p : K)‖ ^ n ≤ r₀ ∧ C * ‖(p : K)‖ ^ n < c ∧
      ∀ t u, ‖u‖ ≤ ‖(p : K)‖ ^ n → c ≤ ‖Z t u i‖ := by
  intro K ι T U _ _ _ p i X Z c C r₀ hc hC hr hp hp1 sep normX unitZ bound crossLower
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hp1
  have hmul : Tendsto (fun n : ℕ => C * ‖(p : K)‖ ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul C
  obtain ⟨n, hn, hsmall⟩ := ((hlim.eventually (gt_mem_nhds hr)).and
    (hmul.eventually (gt_mem_nhds hc))).exists
  refine ⟨n, pow_pos hp n, hn.le, hsmall, ?_⟩
  intro t u hu
  have hu₀ : ‖u‖ ≤ r₀ := hu.trans hn.le
  obtain ⟨j, hj⟩ := unitZ t u hu₀
  exact crossLower (X t) (Z t u) i j hc (sep t) hj (normX t j)
    (lt_of_le_of_lt ((bound t u hu₀ j).trans (mul_le_mul_of_nonneg_left hu hC)) hsmall)

end Q484.Main
