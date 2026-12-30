import Q484.PositiveSection.Affine

theorem Q484.ChartFull.atlasN6CutoffBall {X : Type} [MetricSpace X] (h : X → ℝ)
    (a Lip η : ℝ) (M : ℕ) (hLip : 0 ≤ Lip) (hM : 1 ≤ (M : ℝ))
    (hbudget : a * Lip ≤ (M : ℝ) * η)
    (hlip : ∀ x y, |h x - h y| ≤ Lip * dist x y)
    (x : X) (hcenter : 4 * η ≤ h x) :
    ∀ y ∈ Metric.closedBall x (a / (M : ℝ)), 3 * η ≤ h y := by
  intro y hy
  have hpos : 0 < (M : ℝ) := lt_of_lt_of_le zero_lt_one hM
  have hd : dist x y ≤ a / (M : ℝ) := by
    rw [dist_comm]
    exact Metric.mem_closedBall.mp hy
  have hstep : Lip * (a / (M : ℝ)) ≤ η := by
    rw [← mul_div_assoc, div_le_iff₀ hpos, mul_comm Lip a, mul_comm η]
    exact hbudget
  have hdiff : h x - h y ≤ η :=
    (le_abs_self _).trans ((hlip x y).trans ((mul_le_mul_of_nonneg_left hd hLip).trans hstep))
  linarith
