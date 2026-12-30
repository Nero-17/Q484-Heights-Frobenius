import Q484.Quant.GroupBudget
import Q484.Quant.Fraction
open Filter Topology Real
namespace Q484.Quant
set_option maxHeartbeats 1600000
theorem n15BinaryStageBudget :
∀ {β L a c : ℝ}, 0 < β → β < 1 → 0 < L → 0 < c → L * β < a → ∀ C : ℝ,
  let r := fun y : ℝ => ⌊Real.log 2 * y ^ β / Real.log y⌋₊
  let D := fun y : ℝ => y ^ ((r y : ℝ) / L)
  (∀ᶠ y : ℝ in atTop, 0 < r y ∧ (r y : ℝ) * Real.log y ≤ y ^ β) →
  ∀ᶠ y : ℝ in atTop, 0 < r y ∧ D y ^ L = y ^ r y ∧
    ∀ N : ℕ, c * y / Real.log y ≤ N →
      ∃ (k : ℕ) (x : ℝ), 8 * (r y * k) ≤ N ∧ (N : ℝ) ≤ 16 * r y * k ∧
        0 ≤ x ∧ x ≤ 1 ∧ x ≤ k * (1 / (2 * y)) ∧
        C * D y ^ (-(2 * a) / 2) < (x / 2) ^ r y := by
  intro β L a c hb hb' hl hc hg C
  let r := fun y : ℝ => ⌊Real.log 2 * y ^ β / Real.log y⌋₊
  let D := fun y : ℝ => y ^ ((r y : ℝ) / L)
  intro _ _ bounds
  filter_upwards [bounds, eventually_gt_atTop (1 : ℝ), tendsto_log_atTop.eventually
    (eventually_ge_atTop c), (smaller_power_limit hb').eventually
    (gt_mem_nhds (show 0 < c / 16 by positivity)),
    fraction_eventually_gt (c / 64) β L a C (by positivity) hl hg] with y hrb hy hyc hs hf
  have hy0 := zero_lt_one.trans hy
  have hlog := log_pos hy
  have hr : 0 < r y := hrb.1
  have hfloor : (r y : ℝ) * log y ≤ y ^ β := hrb.2
  have hfrac : C * D y ^ (-a) < (c / 64 / ((r y : ℝ) * log y)) ^ r y :=
    hf (r y) hr hfloor
  refine ⟨hr, ?_, ?_⟩
  · change (y ^ ((r y : ℝ) / L)) ^ L = y ^ r y
    rw [← Real.rpow_mul hy0.le, div_mul_cancel₀ _ hl.ne', Real.rpow_natCast]
  intro N hN
  have hr1 : (1 : ℝ) ≤ r y := by exact_mod_cast Nat.succ_le_of_lt hr
  have hmul := (div_le_iff₀ hlog).mp hN
  have hsize : 16 * (r y : ℝ) ≤ N := by
    change y ^ β / y ^ (1 : ℝ) < c / 16 at hs
    rw [rpow_one, div_lt_iff₀ hy0] at hs
    apply (mul_le_mul_iff_left₀ hlog).mp
    linarith
  obtain ⟨k,hk,hk'⟩ := group_rounding N (r y) hr hsize
  refine ⟨k, c / (32 * ((r y : ℝ) * log y)), hk, hk', by positivity, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity : 0 < 32 * ((r y : ℝ) * log y))]
    have h := le_mul_of_one_le_left hlog.le hr1
    linarith
  · rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hk' hlog.le]
  · rw [show -(2 * a) / 2 = -a by ring,
      show c / (32 * ((r y : ℝ) * log y)) / 2 =
        c / 64 / ((r y : ℝ) * log y) by ring]
    exact hfrac

end Q484.Quant
