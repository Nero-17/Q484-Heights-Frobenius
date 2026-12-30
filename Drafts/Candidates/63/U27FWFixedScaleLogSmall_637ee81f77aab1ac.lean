import Q484.Unnumbered.ApproxLevel

open Filter Asymptotics

theorem Q484.Unnumbered20.u27FWFixedScaleLogSmall : open Filter Asymptotics in
(∀ {ι : Type*} {l : Filter ι} (m : ι → ℕ), Tendsto m l atTop →
 let D := fun i : ι => (2 : ℝ) ^ Real.sqrt (Real.log (m i : ℝ) / Real.log 2);
 Tendsto D l atTop ∧
 ((fun i => Real.log (D i)) =o[l] (fun i => Real.log (m i : ℝ)))) := by
  intro ι l m hm
  refine ⟨Q484.Unnumbered.approx_lower_tendsto.comp hm, ?_⟩
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : Tendsto (fun i => Real.log (m i : ℝ)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)
  have hs : Tendsto (fun i => Real.sqrt (Real.log (m i : ℝ) / Real.log 2)) l atTop :=
    Real.tendsto_sqrt_atTop.comp (ht.atTop_div_const h2)
  refine isLittleO_iff.mpr fun ε hε => ?_
  filter_upwards [hs.eventually (eventually_ge_atTop (1 / ε)),
    ht.eventually (eventually_ge_atTop 0)] with i hi hi0
  change 1 / ε ≤ Real.sqrt (Real.log (m i : ℝ) / Real.log 2) at hi
  change 0 ≤ Real.log (m i : ℝ) at hi0
  let x := Real.sqrt (Real.log (m i : ℝ) / Real.log 2)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have he : 1 ≤ x * ε := (div_le_iff₀ hε).mp hi
  have hx2 : x ^ 2 = Real.log (m i : ℝ) / Real.log 2 :=
    Real.sq_sqrt (div_nonneg hi0 h2.le)
  change ‖Real.log ((2 : ℝ) ^ x)‖ ≤ ε * ‖Real.log (m i : ℝ)‖
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx h2.le), abs_of_nonneg hi0]
  calc
    x * Real.log 2 ≤ (x * ε) * (x * Real.log 2) :=
      le_mul_of_one_le_left (mul_nonneg hx h2.le) he
    _ = ε * (x ^ 2 * Real.log 2) := by ring
    _ = ε * Real.log (m i : ℝ) := by rw [hx2, div_mul_cancel₀ _ h2.ne']
