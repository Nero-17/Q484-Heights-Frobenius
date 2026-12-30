import Q484.QuantFull.OrbitClose

namespace Q484.Quant
open Q484.Main Q484.Stopping Q484.Readout Q484.QuantTheta Q484.Scales Q484.MovingCompare Filter Q484.Upper Q484.Mixed Q484.Tensor
open scoped Classical
set_option maxHeartbeats 6000000

theorem n15BinaryOrbitNear :
open Q484.Quant Q484.Main Q484.Stopping Q484.Readout Q484.QuantTheta Q484.Scales Q484.MovingCompare Filter Q484.Upper Q484.Mixed Q484.Tensor in
open scoped Classical in
∀ {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] [IsUltrametricDist K] {r u : ℕ} {E : ℝ} {z : ι → K}
    {x : QuantitativeInput r u E z} (hr : 0 < r) {d : ℕ} (hd : 0 < d)
    (e : Fin d ≃ Letter ι) {A C : ℝ} (hA : 1 ≤ A) (hsize : 4*(u:ℝ) ≤ A*(Real.log 2/40))
    {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ} {p : ℕ} {stage q m : ℕ → ℕ}
    (stop : Stopped x A C τ U v p stage q m) (j : ℕ) (hj : j < u),
    let k := Fintype.card ι * r
    let a := exponent d k
    ∀ {β L : ℝ}, 0 < L →
    (∀ w : ℕ, w ≤ u-j → a*((1+x.θ)*(k:ℝ))*w < L) →
    let D₂ := fun n i => (x.powerStage A n i) ^ ((⌊Real.log 2 * (x.powerStage A n i) ^ β / Real.log (x.powerStage A n i)⌋₊ : ℝ) / L)
    PaperScale m (fun n => ⌈D₂ n (stage n)⌉₊) →
    Tendsto (fun n => D₂ n j) atTop atTop →
    Tendsto (fun n => Real.log (D₂ n j) / x.powerStage A n j) atTop (nhds 0) →
    Tendsto (fun n => (x.rowBits A 4 n j : ℝ) / Real.log (D₂ n j)) atTop (nhds 0) →
     ∃ η : ℝ, 0 < η ∧
    ∀ᶠ n in atTop, stage n = j →
      let y := x.powerStage A n
      let D := D₂ n j
      let F := powerForms k τ U v C (y (u-1)) y j
      let N := m n ^ k
      ∀ {Γ : Type} (S : AddSubgroup ((Fin k → Letter ι) → ZMod N))
        (g : Γ → (Matrix (Fin d) (Fin d) (ZMod N))ˣ) (γ : Γ)
        (M : (Letter ι → ZMod N) ≃ₗ[ZMod N] (Letter ι → ZMod N)),
        g γ = reindexUnit e M →
        FrequencyBudget
          (S.map (orderedTensor (ZMod N) (Letter ι) k M).toAddEquiv.toAddMonoidHom)
          ((integralSolutions F).toAddSubgroup.map (reduceIntegral N)) (⌈y j⌉₊ ^ ⌊Real.log 2 * (y j) ^ β / Real.log (y j)⌋₊) →
        Q484.QuantTheta.moving x.θ (m := m n) (S.map (permute (wordEquiv k e) N).toAddMonoidHom)
          g (periodVector τ U v ∘ e) (⌈D⌉₊:ℝ) η γ := by
  classical
  intro ι K _ _ _ _ _ _ r u E z x hr d hd e A C hA hsize τ U v p stage q m stop j hj
  intro k a β L hL hgap D₂ scale top sublin hrow
  have hk : 0 < k := Nat.mul_pos Fintype.card_pos hr
  have ha : 0 < a := by unfold a exponent; positivity
  let rate := (1+x.θ)*a*(k:ℝ)
  have ht := x.ht
  have hr₀ : 0 ≤ rate := by unfold rate; positivity
  have hmargin : rate*((u-j:ℕ):ℝ) < L := by
    have h := hgap (u-j) le_rfl
    unfold rate k
    convert h using 1
    ring
  let η := (L-rate*((u-j:ℕ):ℝ))/2
  have hη : 0 < η := half_pos (sub_pos.mpr hmargin)
  let price := η + rate*((u-j:ℕ):ℝ)
  have hq : 0 ≤ price := by unfold price; positivity
  have hqL : price < L := by unfold price η; linarith only [hmargin]
  refine ⟨η,hη,?_⟩
  have hy := x.powerStage_tendsto (zero_lt_one.trans_le hA) hj
  have lim := side_limit (D := fun n => D₂ n j) (y := fun n => x.powerStage A n j)
    (row := fun n => (x.rowBits A 4 n j : ℝ)) (h := fun _ => 0)
    x.sectionCost x.sectionCost hA (Nat.cast_nonneg u) hsize hq hqL top hy hrow sublin
    ((hy.eventually (eventually_ge_atTop 0)).mono fun n hn => by simpa only [mul_zero] using hn)
  let lev := fun n => naturalLevel C (x.powerStage A n (u-1)) (stage n)
  have hlev : Tendsto lev atTop atTop := by
    refine tendsto_atTop.2 fun l => ?_
    filter_upwards [stop,scale.m_top.eventually (eventually_ge_atTop (2*l))] with n h hm
    have hhi : m n ≤ 2 * lev n := h.2.1.le.trans h.2.2.2.2.2.2.1.2.2.2.2.1
    omega
  filter_upwards [lim,top.eventually (eventually_ge_atTop 1),stop,
    hlev.eventually (eventually_ge_atTop 32),hy.eventually (eventually_gt_atTop 0),
    distanceBoth scale d k x.ht' (Real.sqrt (Fintype.card (Fin k → Fin d):ℝ)) 1]
    with n hlim hD h hn hy₀ dist
  intro hjn y D F N Γ S g γ M hg hfreq
  unfold lev at hn
  rw [hjn] at h hn dist
  obtain ⟨_,hme,hrank,hclose,hrows,hpos,hcond,_⟩ := h
  have hm := hme.le.trans hcond.2.2.2.2.1
  change 1 ≤ D at hD
  change 0 < y j at hy₀
  have hthreshold : D^L ≤ ((⌈y j⌉₊ ^ ⌊Real.log 2 * y j ^ β / Real.log (y j)⌋₊ : ℕ) : ℝ) := by
    change (y j ^ ((⌊Real.log 2 * y j ^ β / Real.log (y j)⌋₊ : ℝ) / L)) ^ L ≤ _
    rw [← Real.rpow_mul hy₀.le, div_mul_cancel₀ _ hL.ne', Real.rpow_natCast, Nat.cast_pow]
    exact pow_le_pow_left₀ hy₀.le (Nat.le_ceil _) _
  refine orbitMoving e τ U v F S g γ M hg hthreshold hfreq ?_ ?_ dist.1
  · intro T hi
    let W := equationSpace ℚ F
    have hceil : 1 ≤ (⌈D⌉₊:ℝ) := hD.trans (Nat.le_ceil _)
    have hW : Module.finrank ℚ W ≤ u-j := (equation_rank_transfer F).symm.le.trans hrank
    obtain ⟨w,hw,basis,hv⟩ := x.first_side (x.rowBits A 4 n j) F hrows hpos
    have hw' := (rationalRank (rationalLattice W) W (fun _ h => h)).trans hW
    rw [Module.finrank_eq_card_basis basis,Fintype.card_fin] at hw'
    have hwu := hw'.trans (Nat.sub_le _ _)
    have hq' : η + (1+x.θ)*a*k*w ≤ price :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hw') hr₀)
    have hc := x.sectionCost_pos
    refine sideBudget (wordEquiv k e) T W hw basis hceil hv hq' ?_ (y := L * Real.log D) ?_
    · rw [← mul_assoc]
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hwu) hc.le) (by positivity))).trans hlim.1
    · rw [mul_comm, ← Real.rpow_def_of_pos (zero_lt_one.trans_le hD)]
      exact hi
  · apply hclose.trans
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by have := level_exponents (d := 0) hn hm (Nat.zero_le _); omega)

end Q484.Quant
