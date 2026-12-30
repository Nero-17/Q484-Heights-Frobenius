import Q484.MixedSlots.ThreeGridExpansion
open Q484.Readout Q484.Smooth Q484.Local Q484.PositiveSection Q484.ChartPhysical MvPolynomial
set_option maxHeartbeats 2400000

theorem Q484.ChartPhysical.atlasU10JetPrice :
open Q484.Readout Q484.Smooth Q484.Local Q484.PositiveSection Q484.ChartPhysical MvPolynomial in
∀ {K Vars ι : Type} [Field K] [Fintype Vars] [Fintype ι] {d : ℕ}
    (_ψ : K →+* ℂ) (W : Fin d → ι → MvPolynomial (Vars ⊕ ι) K)
    (q : MvPolynomial (Vars ⊕ ι) K) (J D Q b : ℕ)
    (w : Vars ⊕ ι → ℝ) (T scale : ℝ)
    (_hd : ∀ i j, (W i j).totalDegree ≤ D) (_hq : q.totalDegree ≤ Q)
    (_hw : ∀ i, 0 < w i) (_hT : 1 ≤ T) (_hwt : ∀ i, w i ≤ T)
    (_cost : (b : ℝ) * T ^ (Q + J * D) ≤ (2 : ℝ)^scale)
    (j : Fin d → ℕ), (∑ i, j i) ≤ J →
    let P := nodeDerivativePolynomial (zeroWordD (threeGridField W)) q j
    ∀ e ∈ P.support, (b : ℝ) * (∏ i ∈ e.support, w i ^ e i) ≤ (2 : ℝ)^scale := by
  classical
  intro K Vars ι _ _ _ d ψ W q J D Q b w T scale hd hq hw hT hwt cost j hj P
  let B := ∑ i, ∑ k, simplexMass (MvPolynomial.map ψ (W i k))
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => simplexMass_nonneg _
  have hW (i : Fin d) (k : ι) : simplexMass (MvPolynomial.map ψ (W i k)) ≤ B := by
    exact (Finset.single_le_sum (f := fun l => simplexMass (MvPolynomial.map ψ (W i l)))
      (fun _ _ => simplexMass_nonneg _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun t => ∑ l, simplexMass (MvPolynomial.map ψ (W t l)))
        (fun _ _ => Finset.sum_nonneg fun _ _ => simplexMass_nonneg _) (Finset.mem_univ i))
  have hX (i : Fin d) (k : Vars ⊕ ι) :
      zeroWordD (threeGridField W) i (X k) = threeGridField W i k := by
    rw [zeroWordD_apply, Finset.sum_eq_single k, pderiv_X_self, mul_one]
    · intro l _ h
      rw [pderiv_X_of_ne (Ne.symm h), mul_zero]
    · simp
  have degree : P.totalDegree ≤ Q + J * D := by
    refine (nodeDerivativeBound (A := J) (d := D) (M := simplexMass (MvPolynomial.map ψ q))
      (zeroWordD (threeGridField W)) q ψ hB ?_ ?_ le_rfl hq j
      ((mem_discIndices _ _ _).mpr hj)).1
    · intro i k
      rw [hX]
      cases k with
      | inl k => simpa [threeGridField, simplexMass] using hB
      | inr k => exact hW i k
    · intro i k
      rw [hX]
      cases k with
      | inl k => simp [threeGridField]
      | inr k => exact hd i k
  intro e he
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg b)) cost
  calc
    _ ≤ ∏ i ∈ e.support, T ^ e i :=
      Finset.prod_le_prod (fun i _ => pow_nonneg (hw i).le _)
        (fun i _ => pow_le_pow_left₀ (hw i).le (hwt i) _)
    _ = T ^ (∑ i ∈ e.support, e i) := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := pow_le_pow_right₀ hT ((le_totalDegree he).trans degree)
