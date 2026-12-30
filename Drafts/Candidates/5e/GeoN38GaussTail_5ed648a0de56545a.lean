import Mathlib

open Filter

namespace Q484.Height.GeoN38

theorem gaussTail {ι K : Type} [NormedField K] [IsUltrametricDist K]
    (ρ Cρ p : ℝ) (u : ι → K) (hu : ∀ i, ‖u i‖ < ρ) :
    ∀ (d J : ℕ) (fNorm : ℝ) (c : ι → ℕ → K) (full : ι → K),
    (∀ i n, ‖c i n‖ * ρ ^ n ≤ fNorm * p ^ (Cρ * ((d : ℝ) + J + 1))) →
    (∀ i, HasSum (fun n => c i n * u i ^ n) (full i)) →
    ∀ (H : ℕ) (i : ι),
      ‖full i - ∑ n ∈ Finset.range (H + 1), c i n * u i ^ n‖ ≤
        fNorm * p ^ (Cρ * ((d : ℝ) + J + 1)) * (‖u i‖ / ρ) ^ (H + 1) := by
  intro d J fNorm c full gauss total H i
  have hρ : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) (hu i)
  have hr : 0 ≤ ‖u i‖ / ρ := div_nonneg (norm_nonneg _) hρ.le
  have hr1 : ‖u i‖ / ρ ≤ 1 := (div_le_one hρ).mpr (hu i).le
  have hb : 0 ≤ fNorm * p ^ (Cρ * ((d : ℝ) + J + 1)) :=
    le_trans (mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le 0)) (gauss i 0)
  apply le_of_tendsto ((total i).tendsto_sum_nat.sub_const
    (∑ n ∈ Finset.range (H + 1), c i n * u i ^ n)).norm
  filter_upwards [eventually_ge_atTop (H + 1)] with N hN
  have hs : Finset.range (H + 1) ⊆ Finset.range N := Finset.range_mono hN
  change ‖(∑ n ∈ Finset.range N, c i n * u i ^ n) -
    ∑ n ∈ Finset.range (H + 1), c i n * u i ^ n‖ ≤ _
  rw [← Finset.sum_sdiff hs, add_sub_cancel_right]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hb (pow_nonneg hr _))
  intro n hn
  have hle : H + 1 ≤ n := Nat.le_of_not_gt (fun h =>
    (Finset.mem_sdiff.mp hn).2 (Finset.mem_range.mpr h))
  rw [norm_mul, norm_pow]
  calc
    ‖c i n‖ * ‖u i‖ ^ n = (‖c i n‖ * ρ ^ n) * (‖u i‖ / ρ) ^ n := by
      rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hρ.ne']
    _ ≤ _ := mul_le_mul (gauss i n) (pow_le_pow_of_le_one hr hr1 hle)
      (pow_nonneg hr _) hb

end Q484.Height.GeoN38
