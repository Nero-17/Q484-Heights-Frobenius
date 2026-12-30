import U4ActualIntersectionBudget
open Module Filter Asymptotics
namespace Q484.ShiftU4
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem u4StrongActual1229 {b k : ℕ} (a : ℝ) (m : ℕ → ℕ)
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
        Finset.prod_le_prod (fun j _ => norm_nonneg _) (fun j _ => (hv j).trans hbnd)
      _ = _ := by simp
  have hbudget : D n ^ ((1 : ℝ) / 2 + shift) * originalIntegerCost v ≤ (index : ℝ) := by
    apply (mul_le_mul_of_nonneg_left hcost (Real.rpow_nonneg hd0.le _)).trans
    rw [← Real.rpow_add hd0]
    refine le_trans ?_ hi
    exact (Real.rpow_le_rpow_of_exponent_le hd (show (1 : ℝ) / 2 + shift +
      c * (finrank ℚ (W n) : ℝ) ≤ 1 by unfold shift; linarith)).trans_eq (Real.rpow_one _)
  exact ⟨heq, ⟨v,hbudget⟩, hcov ⟨v,hbudget⟩⟩

#print axioms u4StrongActual1229
end
end Q484.ShiftU4
