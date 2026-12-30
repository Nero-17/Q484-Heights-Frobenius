import Q484.Local.ReceiveScale
import Q484.Local.GroupRankNormalized
open NumberField IsDedekindDomain Q484.Division Q484.Local
open scoped NumberField
theorem Q484.Local.u7GroupRankReceiveScale : (open NumberField IsDedekindDomain Q484.Division Q484.Local in open scoped NumberField in
∀ {Base : Type} [Field Base] [NumberField Base]
    (F : Type) [Field F] [NumberField F] [Algebra Base F]
    (p : ℕ) [Fact p.Prime]
    (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (v : ↥(primesOverFinset place (𝓞 F))),
    let l := FinitePlace.mk (vPrime (NeZero.ne place) v)
    Q484.Local.groupRankAbs l (p : F) = (1 : ℝ) / (p : ℝ) →
    Q484.Local.ballWeight p (vPrime (NeZero.ne place) v) * (Module.finrank ℚ F : ℝ) =
      Q484.Local.groupRankDegree l ∧
    ∀ x : F, Q484.Local.groupRankAbs l x = ‖algebraMap F (receiveField F p place v) x‖) := by
  intro Base _ _ F _ _ _ p hp place _ _ v l h
  have hpF : (p : F) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hpos : 0 < l (p : F) := l.val.pos hpF
  have hd := groupRankDegree_pos l
  have hf : (Module.finrank ℚ F : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have hpLog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.out.one_lt)
  have hlog := congrArg Real.log h
  unfold groupRankAbs at hlog
  rw [Real.log_rpow hpos, one_div, Real.log_inv] at hlog
  have eq : -Real.log (l (p : F)) = groupRankDegree l * Real.log (p : ℝ) := by
    have hh := congrArg (fun y : ℝ => groupRankDegree l * y) hlog
    dsimp only at hh
    rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul, mul_neg] at hh
    exact neg_eq_iff_eq_neg.mpr hh
  have scale : ballWeight p (vPrime (NeZero.ne place) v) * (Module.finrank ℚ F : ℝ) =
      groupRankDegree l := by
    change -Real.log (l (p : F)) / (Module.finrank ℚ F : ℝ) / Real.log (p : ℝ) *
      (Module.finrank ℚ F : ℝ) = groupRankDegree l
    rw [eq, div_right_comm, mul_div_cancel_right₀ _ hpLog.ne', div_mul_cancel₀ _ hf]
  refine ⟨scale, ?_⟩
  intro x
  have hx : l x = ‖algebraMap F (receiveField F p place v) x‖ ^ groupRankDegree l := by
    rw [← scale]
    exact receive_scale F p place v x
  unfold groupRankAbs
  rw [hx, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hd.ne', Real.rpow_one]
