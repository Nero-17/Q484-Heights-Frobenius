import Q484.Tubes.LogLipschitz
open CategoryTheory AlgebraicGeometry Metric Filter Q484.Tubes Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj NNReal

theorem Q484.Tubes.atlasN6CutoffLogBall {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}
    {Idx : Type} [Fintype Idx] {n : ℕ}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (f : A.variety.left ⟶ space Idx K) (i : Idx) (B a : ℝ) (ha : 0 ≤ a)
    (threshold : ∀ (a Lip : ℝ), ∀ᶠ b : ℕ in atTop, ∀ (R : ℕ → ℝ) (M : ℕ → ℕ), Tendsto R atTop atTop →
      Tendsto (fun j => (M j : ℝ) * (R j ^ b)⁻¹) atTop atTop →
      ∀ᶠ j in atTop, 2 ≤ R j ∧ 0 < (R j ^ b)⁻¹ ∧ 2 * (R j ^ b)⁻¹ ≤ 1 ∧
        1 ≤ (M j : ℝ) ∧ a * Lip ≤ (M j : ℝ) * (R j ^ b)⁻¹)
    (ball : ∀ {X : Type} [MetricSpace X] (h : X → ℝ)
    (a Lip «η» : ℝ) (M : ℕ) (hLip : 0 ≤ Lip) (hM : 1 ≤ (M : ℝ))
    (hbudget : a * Lip ≤ (M : ℝ) * «η»)
    (hlip : ∀ x y, |h x - h y| ≤ Lip * dist x y)
    (x : X) (hcenter : 4 * «η» ≤ h x), ∀ y ∈ Metric.closedBall x (a / (M : ℝ)), 3 * «η» ≤ h y) :
    ∀ᶠ b : ℕ in atTop, ∀ (R : ℕ → ℝ) (M : ℕ → ℕ), Tendsto R atTop atTop →
      Tendsto (fun j => (M j : ℝ) * (R j ^ b)⁻¹) atTop atTop →
      ∀ᶠ j in atTop, ∀ z : Fin n → ℂ, ‖z‖ ≤ B →
        4 * (R j ^ b)⁻¹ ≤ projectiveNorm (projectPoint E f (exp (t.symm z))) i →
        ∀ y ∈ closedBall z (a / (M j : ℝ)),
          3 * (R j ^ b)⁻¹ ≤ projectiveNorm (projectPoint E f (exp (t.symm y))) i := by
  let S := closedBall (0 : Fin n → ℂ) (B + 1)
  obtain ⟨L,hL⟩ := log_lipschitz hexp t f i (isCompact_closedBall (0 : Fin n → ℂ) (B+1))
  filter_upwards [threshold a ((L : ℝ) + 1)] with b hb
  intro R M hR hM
  filter_upwards [hb R M hR hM] with j hj
  obtain ⟨_,heta,hs,hpos,hbudget⟩ := hj
  have hL0 : 0 ≤ (L : ℝ) := L.coe_nonneg
  have hstep : a / (M j : ℝ) ≤ 1 := by
    rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one hpos), one_mul]
    exact (le_mul_of_one_le_right ha (by linarith : 1 ≤ (L : ℝ) + 1)).trans
      (hbudget.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith)))
  intro z hz hc y hy
  have hzS : z ∈ S := by
    change z ∈ closedBall (0 : Fin n → ℂ) (B+1)
    rw [mem_closedBall, dist_zero_right]
    linarith
  have hyS : y ∈ S := by
    change dist y (0 : Fin n → ℂ) ≤ B+1
    exact (dist_triangle y z 0).trans (by
      rw [dist_zero_right]
      exact (add_le_add ((mem_closedBall.mp hy).trans hstep) hz).trans (by rw [add_comm]))
  let H := fun x : S => projectiveNorm (projectPoint E f (exp (t.symm x.val))) i
  have hLip : ∀ x y : S, |H x - H y| ≤ (L : ℝ) * dist x y := by
    intro x y
    rw [← Real.dist_eq]
    exact hL.dist_le_mul x.val x.property y.val y.property
  exact ball H a L (R j ^ b)⁻¹ (M j) hL0 hpos
    ((mul_le_mul_of_nonneg_left (by linarith : (L : ℝ) ≤ (L : ℝ) + 1) ha).trans hbudget)
    hLip ⟨z,hzS⟩ hc ⟨y,hyS⟩ hy
