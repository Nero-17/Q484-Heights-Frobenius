import Q484.Local.GroupRankNormalized

open NumberField Q484.Local
open scoped NumberField
set_option maxHeartbeats 2400000

theorem Q484.n22NormalizedRestriction :
∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    (v : NumberField.FinitePlace K) (w : NumberField.FinitePlace F)
    [w.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal],
  let d : ℕ := w.maximalIdeal.asIdeal.ramificationIdx (NumberField.RingOfIntegers K) *
    w.maximalIdeal.asIdeal.inertiaDeg (NumberField.RingOfIntegers K)
  0 < d ∧ Q484.Local.groupRankDegree w = Q484.Local.groupRankDegree v * (d : ℝ) ∧
  (∀ x : K, Q484.Local.groupRankAbs w (algebraMap K F x) = Q484.Local.groupRankAbs v x) ∧
  ∀ (s : F) (N : ℕ),
    (Q484.Local.groupRankAbs w s < Q484.Local.groupRankAbs v (N : K) ↔ w s < w (N : F)) := by
  intro K F _ _ _ _ _ v w _ d
  have hd : 0 < d := Nat.mul_pos (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 K))
    (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 K))
  have he := Ideal.ramificationIdx_tower (R := 𝓞 ℚ) (q := v.maximalIdeal.asIdeal)
    (r := w.maximalIdeal.asIdeal)
  have hf := Ideal.inertiaDeg_tower (R := 𝓞 ℚ) (q := v.maximalIdeal.asIdeal)
    (r := w.maximalIdeal.asIdeal)
  have hdeg : groupRankDegree w = groupRankDegree v * (d : ℝ) := by
    unfold groupRankDegree
    rw [he, hf]
    dsimp only [d]
    push_cast
    ring
  have hres (x : K) : groupRankAbs w (algebraMap K F x) = groupRankAbs v x := by
    have hx : w (algebraMap K F x) = (v x) ^ d := by
      have H := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap
        v.maximalIdeal w.maximalIdeal x
      have hw : FinitePlace.equivHeightOneSpectrum.symm w.maximalIdeal = w :=
        FinitePlace.mk_maximalIdeal w
      have hv : FinitePlace.equivHeightOneSpectrum.symm v.maximalIdeal = v :=
        FinitePlace.mk_maximalIdeal v
      rw [hw, hv] at H
      exact H
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hc : (d : ℝ) * (groupRankDegree w)⁻¹ = (groupRankDegree v)⁻¹ := by
      rw [hdeg, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hd', one_mul]
    unfold groupRankAbs
    rw [hx, ← Real.rpow_natCast_mul (NonnegHomClass.apply_nonneg v x), hc]
  refine ⟨hd, hdeg, hres, ?_⟩
  intro s N
  rw [← hres (N : K), map_natCast]
  exact Real.rpow_lt_rpow_iff (NonnegHomClass.apply_nonneg w s)
    (NonnegHomClass.apply_nonneg w (N : F)) (inv_pos.mpr (groupRankDegree_pos w))

#print axioms Q484.n22NormalizedRestriction
