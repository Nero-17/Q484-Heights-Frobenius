import Q484.Quant.SmallLevel
open Q484.Quant Filter MvPolynomial

theorem Q484.Quant.n15BinaryPowerLevelBound :
∀ {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K] [CharZero K]
    {r u : ℕ} {E : ℝ} {z : ι → K} {x : QuantitativeInput r u E z}
    (hs : x.SmallValue) {b : ℕ} (hb : 1 ≤ b)
    (hk : 1 ≤ ((Fintype.card ι * r : ℕ) : ℝ))
    {a A β L C : ℝ} (ha : 0 < a) (hA : 1 ≤ A)
    (hβ : 0 < β) (hβ' : β < 1) (hl : 0 < L) (hScale : ScaleBound b u C),
    ∀ᶠ n in atTop, ∀ j < u, ∀ m : ℕ,
      powerLevel C (x.powerStage A n (u - 1)) j ≤ (m : ℝ) →
      (m : ℝ) ≤ 2 * powerLevel C (x.powerStage A n (u - 1)) j →
      let y := x.powerStage A n j
      let t := ⌊Real.log 2 * y ^ β / Real.log y⌋₊
      let D := y ^ ((t : ℝ) / L)
      D ≤ stageD β L y ∧
      ‖aeval z (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n))‖ ≤
        (2 : ℝ) ^ (-40 * ((m : ℝ) * D ^ ((1 + x.θ) * a))) := by
  intro ι K _ _ _ _ r u E z x hs b hb hk a A β L C ha hA hβ hβ' hl hScale
  have ht : ∀ᶠ n in atTop, ∀ j ∈ Finset.range u, 1 < x.powerStage A n j := by
    rw [eventually_all_finset]
    intro j hj
    exact (x.powerStage_tendsto (zero_lt_one.trans_le hA) (Finset.mem_range.mp hj)).eventually
      (eventually_gt_atTop 1)
  filter_upwards [ht, hs.powerLevel_bound hb hk ha hA hβ hβ' hl hScale] with n hn h
  intro j hj m hm hm'
  let y := x.powerStage A n j
  have hy : 1 < y := hn j (Finset.mem_range.mpr hj)
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcount : ⌊Real.log 2 * y ^ β / Real.log y⌋₊ ≤ Q484.Quant.groupCount β y := by
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (Real.rpow_nonneg (zero_le_one.trans hy.le) _) hlog)
      (Real.log_nonneg hy.le)
  have hD : y ^ ((⌊Real.log 2 * y ^ β / Real.log y⌋₊ : ℝ) / L) ≤ stageD β L y :=
    Real.rpow_le_rpow_of_exponent_le hy.le
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount) hl.le)
  refine ⟨hD, (h j hj m hm hm').trans ?_⟩
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply mul_le_mul_of_nonpos_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
  exact Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hy.le) _) hD
    (mul_pos (add_pos zero_lt_one x.ht) ha).le
