import Q484.HeightFull.ChosenJetIdealRows
import Q484.Mixed.ReceiveDenominator

open Q484.Local Q484.Smooth Q484.AddChange Q484.Mixed NumberField IsDedekindDomain Q484.Division in
open scoped NumberField Classical in
theorem Q484.Mixed.u10CmRowDenReceive :
∀ {F I S : Type} [Fintype S] [Field F] [NumberField F]
    [AddCommGroup I] {d : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]
    (J : ℕ) (values : S → I → (Fin d → ℕ) → F)
    (D : I → Ideal (𝓞 F)) (r : I → InfinitePlace F → ℝ) (H : ℝ),
    let a := fun u y k (_ : Unit) => values u y k
    ∀ (hD : ∀ y, D y ≠ ⊥)
    (hclear : ∀ u y k, (∑ j,k j) ≤ J → ∀ m, IdealClears (D y) (a u y k m))
    (hr : ∀ y v, 0 ≤ r y v)
    (hcost : ∀ y, normalizedLogNorm (D y) + coefficientCost ∅ (fun _ => 0) (r y) ≤ H),
    ∀ (v : ↥(receivingPlaces F place)) u y k, (∑ j,k j) ≤ J → ∀ m,
      ‖algebraMap F (receiveField F q place ((receivingIndex F place).symm v)) (a u y k m)‖ ≤
        (2:ℝ)^((Module.finrank ℚ F : ℝ) * H / Real.log 2) := by
  intro F I S _ _ _ _ d _ _ _ Base _ _ _ q _ place _ _ J values D r H a hD hclear hr hcost
  intro v u y k hk m
  have hn := mt Ideal.absNorm_eq_zero_iff.mp (hD y)
  refine (receive_denominator q place ((receivingIndex F place).symm v)
    (hclear u y k hk m) _ hn (Ideal.absNorm_mem _)).trans ?_
  refine (padic_integer_inverse_le q (L := ℚ_[q]) (Nat.pos_of_ne_zero hn)).trans ?_
  have hc : 0 ≤ coefficientCost ∅ (fun _ => 0) (r y) := by
    unfold coefficientCost
    rw [Finset.sum_empty, zero_add]
    exact Finset.sum_nonneg fun w _ => mul_nonneg (by positivity) (hr y w)
  have h := (le_add_of_nonneg_right hc).trans (hcost y)
  unfold normalizedLogNorm at h
  have hd : 0 < (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
  have hlog := (div_le_iff₀ hd).mp h
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [show Real.log 2 * ((Module.finrank ℚ F : ℝ) * H / Real.log 2) =
    H * (Module.finrank ℚ F : ℝ) by field_simp; ring]
  exact (Real.log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_ne_zero hn)).mp hlog
