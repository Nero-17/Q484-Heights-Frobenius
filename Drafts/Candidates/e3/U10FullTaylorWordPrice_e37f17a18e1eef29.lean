import Q484.MixedSlots.ThreeGridZeroWordIntegralN7
import Q484.MixedSlots.ThreeGridZeroTaylorDegreeN7

open Q484.ChartPhysical Q484.Readout Q484.PositiveSection Q484.CrystalFull Q484.MixedSlots MvPolynomial
open scoped Classical
set_option maxHeartbeats 2800000
theorem Q484.Mixed.u10FullTaylorWordPrice :
open Q484.ChartPhysical Q484.Readout Q484.PositiveSection Q484.CrystalFull MvPolynomial in
open scoped Classical in
∀ {K Vars ι : Type} [Field K] [CharZero K] [Fintype Vars] [Fintype ι] {d : ℕ}
  (W : Fin d → ι → MvPolynomial (Vars ⊕ ι) K)
  (q : MvPolynomial (Vars ⊕ ι) K) (J s b D : ℕ)
  (w : Vars ⊕ ι → ℝ) (H scale : ℝ)
  (hs : 0 < s) (hb : 0 < b) (hH : 1 ≤ H) (hw : ∀ i, 0 < w i ∧ w i ≤ H)
  (hW : ∀ i l, C (s:K) * W i l ∈ jetIntegral _ (integralClosure ℤ K).toSubring)
  (hq : C (b:K) * q ∈ jetIntegral _ (integralClosure ℤ K).toSubring)
  (hdeg : ∀ i l, (W i l).totalDegree ≤ D)
  (hprice : ((J.factorial * s^J * b : ℕ):ℝ) * H^(q.totalDegree + J*D) ≤ (2:ℝ)^scale),
  let den := J.factorial * s^J * b
  0 < den ∧ ∀ j : Fin d → ℕ, (∑ i, j i) ≤ J →
    let P := nodeDerivativePolynomial (zeroWordD (threeGridField W)) q j
    (∀ e, IsIntegral ℤ ((den:K) * P.coeff e)) ∧
    (∀ e ∈ P.support, (den:ℝ) * (∏ i ∈ e.support, (w i) ^ e i) ≤ (2:ℝ)^scale) := by
  intro K Vars ι _ _ _ _ d W q J s b D w H scale hs hb hH hw hW hq hdeg hprice
  let den := J.factorial * s^J * b
  refine ⟨Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos J) (pow_pos hs J)) hb, ?_⟩
  intro j hj
  constructor
  · intro e
    refine threeGridZeroWordIntegralN7 (threeGridField W) q s b J ?_ hq j hj e
    intro i l
    cases l with
    | inl v => simp [threeGridField]
    | inr l => exact hW i l
  · intro e he
    have step (i : Fin d) (l : Vars ⊕ ι) : (threeGridField W i l).totalDegree ≤ D := by
      cases l with
      | inl v => simp [threeGridField]
      | inr l => exact hdeg i l
    have word (k : ℕ) (u : Fin k → Fin d) :
        (wordDeriv (fun i => zeroWordD (threeGridField W) i) u q).totalDegree ≤ q.totalDegree + k*D := by
      induction k with
      | zero => simp [wordDeriv]
      | succ k ih =>
        have h := ih (Fin.init u)
        rw [← Fin.snoc_init_self u,wordDeriv_snoc,zeroWordD_apply]
        apply totalDegree_finsetSum_le
        intro l _
        refine (totalDegree_mul _ _).trans ((Nat.add_le_add (step _ l)
          ((flowDegree_partial _ _).trans h)).trans ?_)
        rw [Nat.succ_mul]
        omega
    have deg : (nodeDerivativePolynomial (zeroWordD (threeGridField W)) q j).totalDegree ≤
        q.totalDegree + (∑ i, j i)*D := by
      unfold nodeDerivativePolynomial wordCoefficient
      apply totalDegree_finsetSum_le
      intro u _
      split
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C,zero_add]
        exact word _ u
      · simp
    have de : (∑ i ∈ e.support, e i) ≤ q.totalDegree + J*D :=
      (le_totalDegree he).trans (deg.trans (Nat.add_le_add_left (Nat.mul_le_mul_right D hj) _))
    apply le_trans _ hprice
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    calc
      _ ≤ ∏ i ∈ e.support, H ^ e i :=
        Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hw i).1.le _)
          (fun i _ => pow_le_pow_left₀ (hw i).1.le (hw i).2 _)
      _ = H ^ (∑ i ∈ e.support, e i) := (Finset.prod_pow_eq_pow_sum _ _ _)
      _ ≤ _ := pow_le_pow_right₀ hH de
