import Q484.Scales.ULimit
import Q484.Scales.UpperTolerance

namespace Q484.Tensor
open Q484.Scales Filter Asymptotics Real
set_option maxHeartbeats 1600000 in
theorem n50OriginalAlphaBeta :
(∀ {m : ℕ → ℕ} {D : ℕ → ℝ} {k : ℕ} {a : ℝ},
  0 < k → 0 < a → Tendsto m atTop atTop →
  (∀ᶠ i in atTop, 1 < D i) →
  ((fun i => log (smoothR (m i))) =o[atTop] (fun i => log (D i))) →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    let U := (auxU k (m i) : ℝ);
    let q : ℕ := ⌈(m i : ℝ) * D i ^ (a/2)⌉₊;
    0 < q ∧ 4 * U^102 ≤ D i ^ (a/2) ∧ 4 * (m i : ℝ) * U^101 ≤ (q : ℝ) ∧
    ∀ f : ℝ, 0 ≤ f → f ≤ (2 : ℝ)^(-(U^350)) →
      let α := log (1 + 3*f) / log 2;
      let β := (m i : ℝ) / ((m i : ℝ) + (q : ℝ));
      f * U^101 ≤ 1 / 12 ∧
      0 ≤ α ∧ α ≤ (3 / log 2) * (2 : ℝ)^(-(U^350)) ∧
      0 ≤ β ∧ β ≤ (D i ^ (a/2))⁻¹ ∧
      (α + β) * U^101 ≤ U⁻¹ ∧ (α + β) * U^101 < ε) := by
  have finish (U ε f α β tol den : ℝ) (hu : 12 ≤ U) (hε : 0 < ε)
      (he : 1 / ε < U) (hf : 0 ≤ f) (hft : f ≤ tol)
      (ha0 : 0 ≤ α) (ha1 : α ≤ (3 / log 2) * tol)
      (hb0 : 0 ≤ β) (hb1 : β ≤ den)
      (hb : (3 / log 2 * tol + den) * U^102 ≤ 1) :
      f * U^101 ≤ 1 / 12 ∧ 0 ≤ α ∧ α ≤ (3 / log 2) * tol ∧
      0 ≤ β ∧ β ≤ den ∧ (α + β) * U^101 ≤ U⁻¹ ∧ (α + β) * U^101 < ε := by
    have hup : 0 < U := by linarith only [hu]
    have hdiv (x : ℝ) (hx : x ≤ 3 / log 2 * tol + den) : x * U^101 ≤ U⁻¹ := by
      rw [← one_div, le_div_iff₀ hup, mul_assoc, ← pow_succ]
      exact (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ U^102)).trans hb
    have hsum := hdiv (α + β) (add_le_add ha1 hb1)
    refine ⟨?_, ha0, ha1, hb0, hb1, hsum, ?_⟩
    · have hfactor : 1 ≤ (3 : ℝ) / log 2 := by
        rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
        linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hf' := hdiv f (hft.trans ((le_mul_of_one_le_left (hf.trans hft) hfactor).trans
        (le_add_of_nonneg_right (hb0.trans hb1))))
      apply le_trans hf'
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hu
    · have hinv : U⁻¹ < ε := by
        rw [← one_div]
        exact (one_div_lt hup hε).mpr he
      exact lt_of_le_of_lt hsum hinv
  intro m D k a hk ha hm hd hr ε hε
  have hut : Tendsto (fun i => (auxU k (m i) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((U_top hk).comp hm)
  have hl : (fun i => log (auxU k (m i) : ℝ)) =o[atTop] (fun i => log (D i)) :=
    ((U_log k).comp_tendsto hm).trans hr
  filter_upwards [hd, hm.eventually (eventually_gt_atTop 0),
    hut.eventually (eventually_ge_atTop 12),
    hut.eventually (eventually_gt_atTop (1 / ε)),
    hl.bound (show 0 < a / 206 by positivity)] with i hd' hm' hu he hlog
  intro U q
  change (12 : ℝ) ≤ U at hu
  change 1 / ε < U at he
  have hu1 : 1 ≤ U := by linarith
  have hup : 0 < U := by linarith only [hu]
  have hdp : 0 < D i := zero_lt_one.trans hd'
  have hmp : 0 < (m i : ℝ) := by exact_mod_cast hm'
  have hpow : 0 < D i ^ (a / 2) := Real.rpow_pos_of_pos hdp _
  have hh : 4 * U^102 ≤ D i ^ (a / 2) := by
    change ‖log U‖ ≤ a / 206 * ‖log (D i)‖ at hlog
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hu1),
      Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hd'.le)] at hlog
    calc
      _ ≤ U * U^102 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = U^103 := by rw [pow_succ U 102, mul_comm]
      _ ≤ D i ^ (a / 2) := by
        apply (Real.log_le_log_iff (by positivity : 0 < U^103) hpow).mp
        rw [Real.log_pow, Real.log_rpow hdp]
        push_cast
        linarith
  have hceil : (m i : ℝ) * D i ^ (a / 2) ≤ (q : ℝ) := Nat.le_ceil _
  have hqp : 0 < (q : ℝ) := (mul_pos hmp hpow).trans_le hceil
  have hq : 0 < q := by exact_mod_cast hqp
  have hscale : 4 * (m i : ℝ) * U^101 ≤ (q : ℝ) := by
    calc
      _ = (m i : ℝ) * (4 * U^101) := by ring
      _ ≤ (m i : ℝ) * D i ^ (a / 2) := by
        apply mul_le_mul_of_nonneg_left _ hmp.le
        exact (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hu1 (show 101 ≤ (102 : ℕ) by decide)) (by norm_num : (0 : ℝ) ≤ 4)).trans hh
      _ ≤ _ := hceil
  refine ⟨hq, hh, hscale, ?_⟩
  intro f hf hft α β
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  have ha0 : 0 ≤ α := div_nonneg (Real.log_nonneg (by linarith)) h2.le
  have ha1 : α ≤ (3 / log 2) * (2 : ℝ)^(-(U^350)) := by
    unfold α
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ h2.le
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 3*f by linarith)]
  have hb0 : 0 ≤ β := div_nonneg hmp.le (add_pos hmp hqp).le
  have hb1 : β ≤ (D i ^ (a/2))⁻¹ := by
    rw [← one_div]
    exact (div_le_div_iff₀ (add_pos hmp hqp) hpow).mpr (by linarith)
  have hn : 8 ≤ auxU k (m i) := by
    have h : (8 : ℝ) ≤ (auxU k (m i) : ℝ) := by change (8 : ℝ) ≤ U; linarith
    exact_mod_cast h
  have hb := (upper_tolerance hn hh (le_refl (U^102))).2.2
  exact finish U ε f α β ((2 : ℝ)^(-(U^350))) ((D i ^ (a / 2))⁻¹)
    hu hε he hf hft ha0 ha1 hb0 hb1 hb

end Q484.Tensor
