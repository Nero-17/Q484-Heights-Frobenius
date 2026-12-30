import Q484.Quant.Scale

namespace Q484.Quant
set_option maxHeartbeats 1400000

open Filter Topology Asymptotics
theorem n15BinaryGroupCount :
open Filter Topology in
∀ {β : ℝ}, 0 < β →
  let r := fun y : ℝ => ⌊Real.log 2 * y ^ β / Real.log y⌋₊
  (∀ᶠ y : ℝ in atTop, 1 < y ∧ 0 < r y ∧
    Real.log 2 * y ^ β - Real.log y < (r y : ℝ) * Real.log y ∧
    (r y : ℝ) * Real.log y ≤ Real.log 2 * y ^ β ∧
    (r y : ℝ) * Real.log y ≤ y ^ β) ∧
  Tendsto (fun y : ℝ => (r y : ℝ) * Real.log y / y ^ β) atTop (𝓝 (Real.log 2)) := by
  intro β hβ r
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2' : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have bounds (y : ℝ) (hy : 1 < y) :
      Real.log 2 * y ^ β - Real.log y < (r y : ℝ) * Real.log y ∧
      (r y : ℝ) * Real.log y ≤ Real.log 2 * y ^ β := by
    have hp := Real.rpow_pos_of_pos (zero_lt_one.trans hy) β
    have ht := (div_lt_iff₀ (Real.log_pos hy)).mp
      (Nat.lt_floor_add_one (Real.log 2 * y ^ β / Real.log y))
    constructor
    · dsimp only [r]
      linarith
    · exact (le_div_iff₀ (Real.log_pos hy)).mp
        (Nat.floor_le (div_nonneg (mul_nonneg h2.le hp.le) (Real.log_pos hy).le))
  have lim : Tendsto (fun y : ℝ => (r y : ℝ) * Real.log y / y ^ β) atTop (𝓝 (Real.log 2)) := by
    have hl : Tendsto (fun y : ℝ => Real.log 2 - Real.log y / y ^ β) atTop (𝓝 (Real.log 2)) := by
      simpa using (tendsto_const_nhds (x := Real.log 2)).sub
        (isLittleO_log_rpow_atTop hβ).tendsto_div_nhds_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
      have hp := Real.rpow_pos_of_pos (zero_lt_one.trans hy) β
      rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
      exact (bounds y hy).1.le
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
      exact (div_le_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans hy) β)).mpr (bounds y hy).2
  refine ⟨?_, lim⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), lim.eventually (lt_mem_nhds h2)] with y hy ht
  refine ⟨hy, ?_, (bounds y hy).1, (bounds y hy).2, (bounds y hy).2.trans ?_⟩
  · by_contra! h
    have he := Nat.eq_zero_of_le_zero h
    simp [he] at ht
  · exact mul_le_of_le_one_left (Real.rpow_pos_of_pos (zero_lt_one.trans hy) β).le h2'

end Q484.Quant
