import U4ActualIntersectionBudget
import Q484.Scales.Assembly
open Module Filter Asymptotics Q484.Scales Q484.Main Q484.Stopping
namespace Q484.ShiftU4
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def u4Radii1229 {b : ℕ} (W : Submodule ℚ (Fin b → ℚ)) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ v : Basis (Fin (finrank ℚ W)) ℤ (rationalIntegerPoints W),
    ∀ j, ‖fun i : Fin b => ((v j).val i : ℝ)‖ ≤ r}

theorem u4Min1229 {b : ℕ} (W : Submodule ℚ (Fin b → ℚ)) :
    ∃ n : ℕ, IsLeast (u4Radii1229 W) (n : ℝ) := by
  classical
  obtain ⟨hd,hL,hr,e,_⟩ := standardIntersection W
  letI : DiscreteTopology (realIntegerPoints W) := hd
  letI : IsZLattice ℝ (realIntegerPoints W) := hL
  obtain ⟨v,_⟩ := Q484.Unnumbered.efficient_basis (realIntegerPoints W)
  let u : Basis (Fin (finrank ℚ W)) ℤ (rationalIntegerPoints W) :=
    (v.map e.symm).reindex (finCongr hr)
  have hex : ∃ n : ℕ, (n : ℝ) ∈ u4Radii1229 W := by
    obtain ⟨n,hn⟩ := exists_nat_gt (∑ j, ‖fun i : Fin b => ((u j).val i : ℝ)‖)
    refine ⟨n, Nat.cast_nonneg _, u, fun j => le_trans ?_ hn.le⟩
    exact Finset.single_le_sum (f := fun t => ‖fun i : Fin b => ((u t).val i : ℝ)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rintro r ⟨hr0,w,hw⟩
  have hf : (⌊r⌋₊ : ℝ) ∈ u4Radii1229 W := by
    refine ⟨Nat.cast_nonneg _, w, fun j => (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 ?_⟩
    intro i
    have h := (pi_norm_le_iff_of_nonneg hr0).1 (hw j) i
    have hnat : (((w j).val i).natAbs : ℝ) ≤ r := by
      simpa [Real.norm_eq_abs] using h
    have hi := Nat.le_floor hnat
    have hi' : (((w j).val i).natAbs : ℝ) ≤ (⌊r⌋₊ : ℝ) := by exact_mod_cast hi
    simpa [Real.norm_eq_abs] using hi'
  exact le_trans (Nat.cast_le.mpr (Nat.find_min' hex hf)) (Nat.floor_le hr0)

def u4Optimal1229 {b : ℕ} (W : Submodule ℚ (Fin b → ℚ)) : ℝ :=
  ((u4Min1229 W).choose : ℝ)

private theorem u4UniformSelection1229 {ι : ℕ → Type} [∀ n, Nonempty (ι n)]
    (P : ∀ n, ι n → Prop) (h : ∀ f : ∀ n, ι n, ∀ᶠ n in atTop, P n (f n)) :
    ∀ᶠ n in atTop, ∀ i, P n i := by
  classical
  let f : ∀ n, ι n := fun n => if he : ∃ i, ¬ P n i then he.choose else Classical.arbitrary _
  filter_upwards [h f] with n hn i
  by_contra hi
  have he : ∃ i, ¬ P n i := ⟨i,hi⟩
  unfold f at hn
  rw [dif_pos he] at hn
  exact he.choose_spec hn

private theorem u4Selected1229 {b k : ℕ} (a : ℝ) (m : ℕ → ℕ)
    (D B : ℕ → ℝ) (W : ℕ → Submodule ℚ (Fin b → ℚ))
    (S : ∀ n, AddSubgroup ((Fin b → ℤ) ⧸ (reduceCoords b (m n ^ k)).ker))
    (hD : Tendsto D atTop atTop)
    (hB : (fun n => Real.log (B n)) =o[atTop] (fun n => Real.log (D n)))
    (ht : ∀ᶠ n in atTop,
      IsLeast {r : ℝ | 0 ≤ r ∧ ∃ v : Basis (Fin (finrank ℚ (W n))) ℤ
        (rationalIntegerPoints (W n)), ∀ j, ‖fun i : Fin b => ((v j).val i : ℝ)‖ ≤ r} (B n) ∧
      2 * a * k * finrank ℚ (W n) ≤ (1 : ℝ) / 50 ∧
      D n ≤ ((S n ⊔ (integralPart (W n)).map
        (QuotientAddGroup.mk' (reduceCoords b (m n ^ k)).ker)).index : ℝ)) :
    ∀ᶠ n in atTop,
      let N := m n ^ k
      let shift := 2 * a * k * finrank ℚ (W n)
      let index := (S n ⊔ (integralPart (W n)).map
        (QuotientAddGroup.mk' (reduceCoords b N).ker)).index
      Nat.card ((Fin b → ZMod N) ⧸ ((S n).map (coordEquiv b N).toAddMonoidHom ⊔
        (integralPart (W n)).map (reduceCoords b N))) = index ∧
      (∃ v : Basis (Fin (finrank ℚ (W n))) ℤ (rationalIntegerPoints (W n)),
        D n ^ ((1 : ℝ) / 2 + shift) * originalIntegerCost v ≤ (index : ℝ)) ∧
      D n ^ ((1 : ℝ) / 2 / 2 + shift) * ZLattice.covolume (realIntegerPoints (W n))
        ≤ (index : ℝ) := by
  let c : ℝ := 1 / (4 * ((b : ℝ) + 1))
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [ht, hD.eventually (eventually_ge_atTop (1 : ℝ)), hB.bound hc,
    hD.eventually (u4ActualIntersectionBudget (η := 1 / 2) (by norm_num) b).2]
    with n hn hd hl hu
  intro N shift index
  obtain ⟨hmin,hs,hi⟩ := hn
  obtain ⟨hb,v,hv⟩ := hmin.1
  obtain ⟨_,heq,hcov,_⟩ := hu (W n) a (m n) k (S n)
  have hd0 : 0 < D n := by linarith
  have hlog : Real.log (B n) ≤ c * Real.log (D n) := by
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hd)] at hl
    exact (le_abs_self _).trans hl
  have hbnd : B n ≤ D n ^ c := by
    rw [Real.rpow_def_of_pos hd0, mul_comm]
    rcases hb.eq_or_lt with hz | hp
    · exact hz.symm.le.trans (Real.exp_pos _).le
    · exact (Real.exp_log hp).symm.le.trans (Real.exp_le_exp.mpr hlog)
  have hr : (finrank ℚ (W n) : ℝ) ≤ b := by
    exact_mod_cast (show finrank ℚ (W n) ≤ b by
      simpa using (W n).finrank_le)
  have hc' : c * (finrank ℚ (W n) : ℝ) ≤ 1 / 4 := by
    apply (mul_le_mul_of_nonneg_left hr hc.le).trans
    unfold c
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (b + 1))]
    linarith
  have hcost : originalIntegerCost v ≤ D n ^ (c * (finrank ℚ (W n) : ℝ)) := by
    unfold originalIntegerCost
    rw [Real.rpow_mul hd0.le, Real.rpow_natCast]
    calc
      _ ≤ ∏ _j : Fin (finrank ℚ (W n)), D n ^ c :=
        Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => (hv j).trans hbnd)
      _ = _ := by simp
  have hbudget : D n ^ ((1 : ℝ) / 2 + shift) * originalIntegerCost v ≤ (index : ℝ) := by
    apply (mul_le_mul_of_nonneg_left hcost (Real.rpow_nonneg hd0.le _)).trans
    rw [← Real.rpow_add hd0]
    refine le_trans ?_ hi
    exact (Real.rpow_le_rpow_of_exponent_le hd (show (1 : ℝ) / 2 + shift +
      c * (finrank ℚ (W n) : ℝ) ≤ 1 by unfold shift; linarith)).trans_eq (Real.rpow_one _)
  exact ⟨heq, ⟨v,hbudget⟩, hcov ⟨v,hbudget⟩⟩

theorem u4Uniform1229 {b d k : ℕ} (hb : 0 < b) (hk : 0 < k)
    {ι : ℕ → Type} [∀ n, Nonempty (ι n)]
    (j m : ∀ n, ι n → ℕ) (W : ∀ n, ι n → Submodule ℚ (Fin b → ℚ))
    (S : ∀ n i, AddSubgroup ((Fin b → ℤ) ⧸ (reduceCoords b (m n i ^ k)).ker))
    (hj : ∀ᶠ n in atTop, ∀ i, j n i < d)
    (hB : ∀ f : ∀ n, ι n, (fun n => Real.log (u4Optimal1229 (W n (f n)))) =o[atTop]
      (fun n => Real.log (degree b n (j n (f n)) : ℝ)))
    (hi : ∀ᶠ n in atTop, ∀ i, degree b n (j n i) ≤
      (S n i ⊔ (integralPart (W n i)).map
        (QuotientAddGroup.mk' (reduceCoords b (m n i ^ k)).ker)).index) :
    ∀ᶠ n in atTop, ∀ i,
      let D := (degree b n (j n i) : ℝ)
      let N := m n i ^ k
      let shift := 2 * (1 / (100 * (b : ℝ) * k)) * k * finrank ℚ (W n i)
      let index := (S n i ⊔ (integralPart (W n i)).map
        (QuotientAddGroup.mk' (reduceCoords b N).ker)).index
      Nat.card ((Fin b → ZMod N) ⧸ ((S n i).map (coordEquiv b N).toAddMonoidHom ⊔
        (integralPart (W n i)).map (reduceCoords b N))) = index ∧
      (∃ v : Basis (Fin (finrank ℚ (W n i))) ℤ (rationalIntegerPoints (W n i)),
        D ^ ((1 : ℝ) / 2 + shift) * originalIntegerCost v ≤ (index : ℝ)) ∧
      D ^ ((1 : ℝ) / 2 / 2 + shift) * ZLattice.covolume (realIntegerPoints (W n i))
        ≤ (index : ℝ) := by
  apply u4UniformSelection1229
  intro f
  have hj' : ∀ᶠ n in atTop, j n (f n) < d := hj.mono fun n h => h (f n)
  have hd : Tendsto (fun n => (degree b n (j n (f n)) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (degree_top_stages hb hj')
  refine u4Selected1229 (b := b) (k := k) (1 / (100 * (b : ℝ) * k))
    (fun n => m n (f n)) _ (fun n => u4Optimal1229 (W n (f n)))
    (fun n => W n (f n)) (fun n => S n (f n)) hd (hB f) ?_
  filter_upwards [hi] with n hn
  refine ⟨(u4Min1229 (W n (f n))).choose_spec, ?_, Nat.cast_le.mpr (hn (f n))⟩
  have hr : (finrank ℚ (W n (f n)) : ℝ) ≤ b := by
    exact_mod_cast (show finrank ℚ (W n (f n)) ≤ b by simpa using (W n (f n)).finrank_le)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  calc
    _ ≤ 2 * (1 / (100 * (b : ℝ) * k)) * k * b :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = (1 : ℝ) / 50 := by field_simp <;> ring

#print axioms u4Min1229
#print axioms u4Uniform1229
end
end Q484.ShiftU4
