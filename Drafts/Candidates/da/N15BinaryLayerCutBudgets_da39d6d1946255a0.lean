import Q484.QuantFull.LayerClose
open Q484.Quant Q484.Main Q484.Stopping Q484.Readout Q484.QuantTheta Q484.Scales Q484.MovingCompare Filter Topology
open scoped Classical

set_option maxHeartbeats 4500000
theorem Q484.Quant.n15BinaryLayerCutBudgets :
open Q484.Quant Q484.Main Q484.Stopping Q484.Readout Q484.QuantTheta Q484.Scales Q484.MovingCompare Filter Topology in
open scoped Classical in
∀ {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] [IsUltrametricDist K] {r u : ℕ} {E : ℝ} {z : ι → K}
    (x : QuantitativeInput r u E z) (hr : 0 < r) {d : ℕ} (hd : 0 < d)
    (e : (Fin (Fintype.card ι * r) → Fin d) ≃ (Fin (Fintype.card ι * r) → Letter ι))
    {A C : ℝ} (hA : 1 ≤ A) (hsize : 4*(u:ℝ) ≤ A*(Real.log 2/40))
    {τ : ℂ} (hτ : τ ≠ 0) {U : Matrix ι ι ℂ} (hu : U.det ≠ 0)
    {v : ι → ℂ} {p : ℕ} {stage q m : ℕ → ℕ}
    (stop : Stopped x A C τ U v p stage q m) (j : ℕ) (hj : j < u)
    {β L : ℝ} (hβ : 0 < β) (hβ' : β < 1) (hL : 0 < L),
    let k := Fintype.card ι * r
    let a := exponent d k
    let y := fun n => x.powerStage A n j
    let D := fun n => y n ^ ((⌊Real.log 2 * y n ^ β / Real.log (y n)⌋₊ : ℝ) / L)
    (∀ w : ℕ, w ≤ u-j → a*((1+x.θ)*(k:ℝ))*w < L) →
    Tendsto m atTop atTop →
    Tendsto D atTop atTop →
    Tendsto (fun n => (x.rowBits A 4 n j : ℝ) / Real.log (D n)) atTop (𝓝 0) →
    Tendsto (fun n => Real.log (D n) / y n) atTop (𝓝 0) →
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, stage n = j →
      let F := powerForms k τ U v C (x.powerStage A n (u-1)) (x.powerStage A n) j
      let W := equationSpace ℚ F
      let V := W ⊓ LinearMap.ker (integralForm ℚ (x.c n))
      ∀ {N : ℕ} (S : AddSubgroup ((Fin k → Letter ι) → ZMod N)),
        let idx := fun T => ((S ⊔ (rationalLattice T).toAddSubgroup.map (reduceIntegral N)).index : ℝ)
        let group := S.map (permute e N).toAddMonoidHom
        (D n ^ L ≤ idx W → Q484.ThetaPlace.satisfies x.θ group (⌈D n⌉₊:ℝ) η (pull e W)) ∧
        ((∀ w : ι → ℂ, ∀ l ∈ equationSpace ℂ F, tensorShear k w l ∈ equationSpace ℂ F) →
          Real.exp ((Real.log 2/40)*y n) ≤ idx V →
          V ≠ ⊥ ∧ Q484.ThetaPlace.satisfies x.θ group (⌈D n⌉₊:ℝ) η (pull e V)) := by
  intro ι K _ _ _ _ _ _ r u E z x hr d hd e A C hA hsize τ hτ U hu v p stage q₀ m stop j hj β L _ _ _ k a y D₂ hgap hmtop top hrow hsub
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
  let q := η + rate*((u-j:ℕ):ℝ)
  have hq : 0 ≤ q := by unfold q; positivity
  have hqL : q < L := by unfold q η; linarith only [hmargin]
  refine ⟨η,hη,?_⟩
  have hy := x.powerStage_tendsto (zero_lt_one.trans_le hA) hj
  have hh : ∀ᶠ n in atTop, A * Real.log (coeffHeight (x.f n)) ≤ y n := by
    have hu₀ := Nat.zero_lt_of_lt hj
    filter_upwards [x.powerStage_monotone hr hu₀ hA] with n hn
    simpa only [y, Q484.Quant.QuantitativeInput.powerStage] using hn.1 (show 0 ∈ Set.Iio u from hu₀) (show j ∈ Set.Iio u from hj) (Nat.zero_le j)
  have lim := side_limit (D := D₂) (y := y) (row := fun n => (x.rowBits A 4 n j : ℝ))
    (h := fun n => Real.log (coeffHeight (x.f n))) x.sectionCost x.sectionCost hA
    (Nat.cast_nonneg u) hsize hq hqL top hy hrow hsub hh
  let lev := fun n => naturalLevel C (x.powerStage A n (u-1)) (stage n)
  have hlev : Tendsto lev atTop atTop := by
    refine tendsto_atTop.2 fun l => ?_
    filter_upwards [stop,hmtop.eventually (eventually_ge_atTop (2*l))] with n h hm
    have hhi : m n ≤ 2 * lev n := h.2.1.le.trans h.2.2.2.2.2.2.1.2.2.2.2.1
    omega
  filter_upwards [lim,top.eventually (eventually_ge_atTop 1),stop,
    hlev.eventually (two_samples hτ hu v hk)] with n hlim hD h two
  intro hjn F W V N S idx group
  unfold lev at two
  rw [hjn] at h two
  obtain ⟨_,_,hrank,hclose,hF,hpos,_⟩ := h
  let D := D₂ n
  change 1 ≤ D at hD
  have hceil : 1 ≤ (⌈D⌉₊:ℝ) := hD.trans (Nat.le_ceil _)
  have hW : Module.finrank ℚ W ≤ u-j := (equation_rank_transfer F).symm.le.trans hrank
  have width {U : Submodule ℚ ((Fin k → Letter ι) → ℚ)} (hU : U ≤ W)
      {w : ℕ} (v : Module.Basis (Fin w) ℤ (rationalLattice U)) :
      w ≤ u ∧ η + (1+x.θ)*a*k*w ≤ q := by
    have hw := (rationalRank (rationalLattice U) U (fun _ h => h)).trans
      ((Submodule.finrank_mono hU).trans hW)
    rw [Module.finrank_eq_card_basis v,Fintype.card_fin] at hw
    exact ⟨hw.trans (Nat.sub_le _ _),add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hw) hr₀)⟩
  have hc := x.sectionCost_pos
  constructor
  · intro hi
    obtain ⟨w,hw,v,hv⟩ := x.first_side (x.rowBits A 4 n j) F hF hpos
    obtain ⟨hwu,hq'⟩ := width (U := W) le_rfl v
    refine sideBudget e S W hw v hceil hv hq' ?_ (y := L * Real.log D) ?_
    · rw [← mul_assoc]
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hwu) hc.le) (by positivity))).trans hlim.1
    · rw [mul_comm, ← Real.rpow_def_of_pos (zero_lt_one.trans_le hD)]
      exact hi
  · intro stable hi
    have hV := cut_ne_bot F (x.c n) (two _ stable hclose)
    refine ⟨hV,?_⟩
    obtain ⟨w,hw,v,hv⟩ := x.section_side n (x.rowBits A 4 n j) F hF hV
    obtain ⟨hwu,hq'⟩ := width (U := V) inf_le_left v
    have hlog := Real.log_nonneg ((by norm_num : (1:ℝ) ≤ 2).trans (coeffHeight_min (x.f n)))
    refine sideBudget e S V hw v hceil hv hq' ?_ hi
    exact (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hwu) (by positivity))).trans hlim.2

