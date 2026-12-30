import Q484.Quant.LayerParameters
import N15BinaryGroupCount
open Q484.Quant Q484.Main Filter Topology

theorem Q484.Quant.n15BinaryLayerLimits :
open Q484.Quant Q484.Main Filter Topology in
∀ {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] {d u : ℕ} {E : ℝ} {z : ι → K}
    (x : QuantitativeInput d u E z) {A : ℝ} (hA : 1 ≤ A) (j : ℕ) (hj : j < u)
    {β L : ℝ} (hβ : 0 < β) (hL : 0 < L),
    let y := fun n => x.powerStage A n j
    let r := fun n => ⌊Real.log 2 * y n ^ β / Real.log (y n)⌋₊
    let D := fun n => y n ^ ((r n : ℝ) / L)
    Tendsto (fun n => Real.log (stageD β L (y n)) / y n) atTop (𝓝 0) →
    Tendsto (fun n => (x.rowBits A 4 n j : ℝ) / Real.log (stageD β L (y n))) atTop (𝓝 0) →
    (1 ≤ j → Tendsto (fun n => Real.log (coeffHeight (x.f n)) /
      Real.log (stageD β L (y n))) atTop (𝓝 0)) →
    Tendsto (fun n => Real.log (D n) / Real.log (stageD β L (y n))) atTop (𝓝 (Real.log 2)) ∧
    Tendsto (fun n => Real.log (D n) / y n) atTop (𝓝 0) ∧
    Tendsto (fun n => (x.rowBits A 4 n j : ℝ) / Real.log (D n)) atTop (𝓝 0) ∧
    (1 ≤ j → Tendsto (fun n => Real.log (coeffHeight (x.f n)) /
      Real.log (D n)) atTop (𝓝 0)) := by
  intro ι K _ _ _ _ _ d u E z x A hA j hj β L hβ hL y r D hlim hrows hcoeff
  have hy : Tendsto y atTop atTop := x.powerStage_tendsto (zero_lt_one.trans_le hA) hj
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn : Tendsto (fun n => Real.log (stageD β L (y n)) / y n ^ β)
      atTop (𝓝 (1 / L)) := (log_stageD_limit hβ L).comp hy
  have hd : Tendsto (fun n => Real.log (D n) / y n ^ β)
      atTop (𝓝 (Real.log 2 / L)) := by
    refine (((n15BinaryGroupCount hβ).2.comp hy).div_const L).congr' ?_
    filter_upwards [hy.eventually (eventually_gt_atTop (0 : ℝ))] with n h
    change (r n : ℝ) * Real.log (y n) / y n ^ β / L =
      Real.log (y n ^ ((r n : ℝ) / L)) / y n ^ β
    rw [Real.log_rpow h]
    ring
  have hratio : Tendsto (fun n => Real.log (D n) / Real.log (stageD β L (y n)))
      atTop (𝓝 (Real.log 2)) := by
    have h := hd.div hn (by positivity)
    rw [div_div_div_cancel_right₀ hL.ne', div_one] at h
    refine h.congr' ?_
    filter_upwards [hy.eventually (eventually_gt_atTop (0 : ℝ))] with n h
    exact div_div_div_cancel_right₀ (Real.rpow_pos_of_pos h β).ne' _ _
  have hne : ∀ᶠ n in atTop, Real.log (stageD β L (y n)) ≠ 0 := by
    filter_upwards [hn.eventually (lt_mem_nhds (show (0 : ℝ) < 1 / L by positivity))] with n hn'
    intro he
    change 0 < Real.log (stageD β L (y n)) / y n ^ β at hn'
    simp [he] at hn'
  refine ⟨hratio, ?_, ?_, ?_⟩
  · have h := hratio.mul hlim
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hne] with n h
    change Real.log (D n) / Real.log (stageD β L (y n)) *
      (Real.log (stageD β L (y n)) / y n) = _
    rw [← mul_div_assoc, div_mul_cancel₀ _ h]
  · have h := hrows.div hratio htwo.ne'
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards [hne] with n h
    exact div_div_div_cancel_right₀ h _ _
  · intro hj'
    have h := (hcoeff hj').div hratio htwo.ne'
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards [hne] with n h
    exact div_div_div_cancel_right₀ h _ _
