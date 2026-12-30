import Q484.Quant.MovingPaper
import N15BinaryGroupCount

namespace Q484.Quant
open Filter Topology Asymptotics Q484.Scales
set_option maxHeartbeats 2500000

theorem n15BinaryMovingPaper :
open Q484.Quant Q484.Scales Filter in
∀ {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K] [CharZero K]
    {r u : ℕ} {E : ℝ} {z : ι → K}
    (x : QuantitativeInput r u E z)
    (hk : 1 ≤ ((Fintype.card ι * r : ℕ) : ℝ))
    {A C β L : ℝ} {b : ℕ} (hA : 1 ≤ A) (hb : 1 ≤ b) (hC : ScaleBound b u C)
    (hβ : 0 < β) (hβ' : β < 1) (hl : 0 < L)
    {j m : ℕ → ℕ} (hs : ∀ᶠ n in atTop, j n < u ∧
      powerLevel C (x.powerStage A n (u-1)) (j n) ≤ (m n : ℝ) ∧
      (m n : ℝ) ≤ 2 * powerLevel C (x.powerStage A n (u-1)) (j n)),
    let y := fun n => x.powerStage A n (j n)
    let D := fun n => y n ^ ((⌊Real.log 2 * y n ^ β / Real.log (y n)⌋₊ : ℝ) / L)
    PaperScale m (fun n => ⌈D n⌉₊) ∧ Tendsto D atTop atTop := by
  intro ι K _ _ _ _ r u E z x hk A C β L b hA hb hC hβ hβ' hl j m hs y D
  have hy : Tendsto y atTop atTop :=
    (x.moving_stage hk hA (show (0 : ℝ) ≤ 4 by norm_num) j (hs.mono fun _ h => h.1)).1
  have old := x.moving_paper hk hA hb hC hβ hβ' hl (j := j) (m := m) hs
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnew : Tendsto (fun n => Real.log (D n) / y n ^ β) atTop (𝓝 (Real.log 2 / L)) := by
    refine (((n15BinaryGroupCount hβ).2.comp hy).div_const L).congr' ?_
    filter_upwards [hy.eventually (eventually_gt_atTop 0)] with n hn
    simp only [Function.comp_apply, D, Real.log_rpow hn]
    ring
  have transfer (f g : ℕ → ℝ) (c d : ℝ) (hc : 0 < c) (hd : 0 < d)
      (hf : Tendsto (fun n => Real.log (f n) / y n ^ β) atTop (𝓝 c))
      (hg : Tendsto (fun n => Real.log (g n) / y n ^ β) atTop (𝓝 d))
      (ft : Tendsto f atTop atTop) (gt : Tendsto g atTop atTop) :
      (fun n => Real.log (⌈f n⌉₊ : ℝ)) =O[atTop] (fun n => Real.log (⌈g n⌉₊ : ℝ)) := by
    refine isBigO_iff.mpr ⟨2 * (2*c) / (d/2), ?_⟩
    filter_upwards [ft.eventually (eventually_ge_atTop 2), gt.eventually (eventually_ge_atTop 2),
      hy.eventually (eventually_gt_atTop 0), hf.eventually (gt_mem_nhds (show c < 2*c by linarith)),
      hg.eventually (lt_mem_nhds (half_lt_self hd))] with n fn gn yn fn' gn'
    have hp := Real.rpow_pos_of_pos yn β
    have hu := (div_lt_iff₀ hp).mp fn'
    have hv := (lt_div_iff₀ hp).mp gn'
    have hf1 : 1 ≤ f n := by linarith
    have hg1 : 1 ≤ g n := by linarith
    have hceil : (⌈f n⌉₊ : ℝ) ≤ f n ^ 2 :=
      (Nat.ceil_lt_add_one (zero_le_one.trans hf1)).le.trans (by nlinarith)
    have hlog := Real.log_le_log (zero_lt_one.trans_le (hf1.trans (Nat.le_ceil _))) hceil
    rw [Real.log_pow, Nat.cast_ofNat] at hlog
    have hgl := Real.log_le_log (zero_lt_one.trans_le hg1) (Nat.le_ceil (g n))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (hf1.trans (Nat.le_ceil _))),
      abs_of_nonneg (Real.log_nonneg (hg1.trans (Nat.le_ceil _))), div_mul_eq_mul_div]
    apply (le_div_iff₀ (half_pos hd)).mpr
    nlinarith [mul_le_mul_of_nonneg_right (hlog.trans (mul_le_mul_of_nonneg_left hu.le (by norm_num))) (half_pos hd).le,
      mul_le_mul_of_nonneg_left (hv.le.trans hgl) (show 0 ≤ 2*(2*c) by positivity)]
  have ht : Tendsto D atTop atTop := by
    have hlog : Tendsto (fun n => Real.log (D n)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_
        (((tendsto_rpow_atTop hβ).comp hy).const_mul_atTop (half_pos (div_pos h2 hl)))
      filter_upwards [hy.eventually (eventually_gt_atTop 0),
        hnew.eventually (lt_mem_nhds (half_lt_self (div_pos h2 hl)))] with n hn h
      exact ((lt_div_iff₀ (Real.rpow_pos_of_pos hn β)).mp h).le
    refine (Real.tendsto_exp_atTop.comp hlog).congr' ?_
    filter_upwards [hy.eventually (eventually_gt_atTop 0)] with n hn
    exact Real.exp_log (Real.rpow_pos_of_pos hn _)
  have he := (log_stageD_limit hβ L).comp hy
  have het := (stageD_top hβ hl).comp hy
  refine ⟨⟨old.m_top, ?_, old.log_R.trans_isBigO (transfer (stageD β L ∘ y) D _ _
    (one_div_pos.mpr hl) (div_pos h2 hl) he hnew het ht),
    (transfer D (stageD β L ∘ y) _ _ (div_pos h2 hl) (one_div_pos.mpr hl) hnew he ht het).trans_isLittleO old.log_D⟩, ht⟩
  apply tendsto_atTop.mpr
  intro b'
  filter_upwards [ht.eventually (eventually_ge_atTop (b' : ℝ))] with n hn
  exact_mod_cast hn.trans (Nat.le_ceil (D n))

end Q484.Quant
