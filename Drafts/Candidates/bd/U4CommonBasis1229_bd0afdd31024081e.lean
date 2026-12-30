import U4OptimalUniform1229
open Module Filter Asymptotics Q484.Scales Q484.Main Q484.Stopping
namespace Q484.ShiftU4
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

def u4Chosen1229 {b : ℕ} (W : Submodule ℚ (Fin b → ℚ)) :
    Basis (Fin (finrank ℚ W)) ℤ (rationalIntegerPoints W) :=
  (u4Min1229 W).choose_spec.1.2.choose

theorem u4ChosenSpec1229 {b : ℕ} (W : Submodule ℚ (Fin b → ℚ)) :
    IsLeast (u4Radii1229 W) (u4Optimal1229 W) ∧
    (∀ j, ‖fun i : Fin b => ((u4Chosen1229 W j).val i : ℝ)‖ ≤ u4Optimal1229 W) ∧
    (∀ j i, |((u4Chosen1229 W j).val i : ℝ)| ≤ u4Optimal1229 W) := by
  have hv : ∀ j, ‖fun i : Fin b => ((u4Chosen1229 W j).val i : ℝ)‖ ≤ u4Optimal1229 W :=
    (u4Min1229 W).choose_spec.1.2.choose_spec
  refine ⟨(u4Min1229 W).choose_spec, hv, fun j i => ?_⟩
  simpa only [Real.norm_eq_abs] using
    (pi_norm_le_iff_of_nonneg (show 0 ≤ u4Optimal1229 W from
      (u4Min1229 W).choose_spec.1.1)).1 (hv j) i

theorem u4CommonBasis1229 {b d k : ℕ} (hb : 0 < b) (hk : 0 < k)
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
      D ^ ((1 : ℝ) / 2 + shift) * originalIntegerCost (u4Chosen1229 (W n i)) ≤
        (index : ℝ) ∧
      D ^ ((1 : ℝ) / 2 / 2 + shift) * ZLattice.covolume (realIntegerPoints (W n i))
        ≤ (index : ℝ) := by
  classical
  let c : ℝ := 1 / (4 * ((b : ℝ) + 1))
  have hc : 0 < c := by unfold c; positivity
  let P := fun n (i : ι n) =>
    1 ≤ (degree b n (j n i) : ℝ) ∧
    u4Optimal1229 (W n i) ≤ (degree b n (j n i) : ℝ) ^ c
  have hp : ∀ᶠ n in atTop, ∀ i, P n i := by
    let f : ∀ n, ι n := fun n =>
      if he : ∃ i, ¬ P n i then he.choose else Classical.arbitrary _
    have hj' : ∀ᶠ n in atTop, j n (f n) < d := hj.mono fun n h => h (f n)
    have hd : Tendsto (fun n => (degree b n (j n (f n)) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (degree_top_stages hb hj')
    filter_upwards [hd.eventually (eventually_ge_atTop (1 : ℝ)), (hB f).bound hc]
      with n hn hl i
    have hsel : P n (f n) := by
      refine ⟨hn, ?_⟩
      have hd0 : 0 < (degree b n (j n (f n)) : ℝ) := lt_of_lt_of_le zero_lt_one hn
      simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hn)] at hl
      rw [Real.rpow_def_of_pos hd0, mul_comm]
      have h0 : 0 ≤ u4Optimal1229 (W n (f n)) :=
        (u4Min1229 (W n (f n))).choose_spec.1.1
      rcases h0.eq_or_lt with hz | hz
      · exact hz.symm.le.trans (Real.exp_pos _).le
      · exact (Real.exp_log hz).symm.le.trans (Real.exp_le_exp.mpr ((le_abs_self _).trans hl))
    by_contra h
    have he : ∃ i, ¬ P n i := ⟨i,h⟩
    unfold f at hsel
    rw [dif_pos he] at hsel
    exact he.choose_spec hsel
  filter_upwards [u4Uniform1229 hb hk j m W S hj hB hi, hp, hi] with n hu hn hidx
  intro i D N shift index
  refine ⟨(hu i).1, ?_, (hu i).2.2⟩
  have hd : 1 ≤ D := (hn i).1
  have hd0 : 0 < D := lt_of_lt_of_le zero_lt_one hd
  have hr : (finrank ℚ (W n i) : ℝ) ≤ b := by
    exact_mod_cast (show finrank ℚ (W n i) ≤ b by simpa using (W n i).finrank_le)
  have hs : shift ≤ 1 / 50 := by
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    unfold shift
    calc
      _ ≤ 2 * (1 / (100 * (b : ℝ) * k)) * k * b :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ = (1 : ℝ) / 50 := by field_simp <;> ring
  have hc' : c * (finrank ℚ (W n i) : ℝ) ≤ 1 / 4 := by
    apply (mul_le_mul_of_nonneg_left hr hc.le).trans
    unfold c
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (b + 1))]
    linarith
  have hcost : originalIntegerCost (u4Chosen1229 (W n i)) ≤
      D ^ (c * (finrank ℚ (W n i) : ℝ)) := by
    unfold originalIntegerCost
    rw [Real.rpow_mul hd0.le, Real.rpow_natCast]
    calc
      _ ≤ ∏ _j : Fin (finrank ℚ (W n i)), D ^ c :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          (fun t _ => ((u4ChosenSpec1229 (W n i)).2.1 t).trans (hn i).2)
      _ = _ := by simp
  apply (mul_le_mul_of_nonneg_left hcost (Real.rpow_nonneg hd0.le _)).trans
  rw [← Real.rpow_add hd0]
  have hindex : D ≤ (index : ℝ) := Nat.cast_le.mpr (hidx i)
  exact (Real.rpow_le_rpow_of_exponent_le hd (show (1 : ℝ) / 2 + shift +
    c * (finrank ℚ (W n i) : ℝ) ≤ 1 by linarith)).trans ((Real.rpow_one _).le.trans hindex)

#print axioms u4CommonBasis1229
end
end Q484.ShiftU4
