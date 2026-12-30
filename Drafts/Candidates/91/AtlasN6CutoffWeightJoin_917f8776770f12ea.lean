import AtlasN6CutoffThreshold
import AtlasN6CutoffBall
import AtlasN6CutoffWeight
open Filter Metric MeasureTheory

theorem Q484.PositiveSection.atlasN6CutoffWeightJoin {X : Type} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    (h : X → ℝ) (a L : ℝ) (ha : 0 < a) (hL : 0 ≤ L)
    (hlip : ∀ x y, |h x - h y| ≤ L * dist x y) :
    ∀ᶠ b : ℕ in atTop, ∀ (R : ℕ → ℝ) (M : ℕ → ℕ), Tendsto R atTop atTop →
      Tendsto (fun j => (M j : ℝ) * (R j ^ b)⁻¹) atTop atTop →
      ∀ᶠ j in atTop, ∀ x : X, 4 * (R j ^ b)⁻¹ ≤ h x →
        let S := closedBall x (a / (M j : ℝ))
        (∀ y ∈ S, 3 * (R j ^ b)⁻¹ ≤ h y) ∧
        ∀ (w : X → ℝ) (f : X → ℂ) (Lip C : ℝ), 0 ≤ Lip → 0 ≤ C →
          (∀ y ∈ S, 0 < w y) →
          (∀ y ∈ S, |Real.log (w x) - Real.log (w y)| ≤ Lip * dist y x) →
          IntegrableOn (fun y => ‖f y‖ ^ 2) S μ →
          IntegrableOn (fun y => (‖f y‖ * w y ^ M j) ^ 2) S μ →
          ((∀ y ∈ S, 2 * (R j ^ b)⁻¹ ≤ h y) →
            ‖f x‖ ^ 2 ≤ C * ∫ y in S, ‖f y‖ ^ 2 ∂μ) →
          (∀ y ∈ S, w x ^ M j ≤ Real.exp (a * Lip) * w y ^ M j) ∧
          (‖f x‖ * w x ^ M j) ^ 2 ≤ C * Real.exp (a * Lip) ^ 2 *
            ∫ y in S, (‖f y‖ * w y ^ M j) ^ 2 ∂μ := by
  filter_upwards [Q484.ChartFull.atlasN6CutoffThreshold a L] with b hb
  intro R M hR hM
  filter_upwards [hb R M hR hM] with j hj
  obtain ⟨_, heta, _, hm, hbudget⟩ := hj
  intro x hx S
  have hthree := Q484.ChartFull.atlasN6CutoffBall h a L (R j ^ b)⁻¹ (M j)
    hL hm hbudget hlip x hx
  refine ⟨hthree, ?_⟩
  intro w f Lip C hLip hC hw hl hf hwf hmean
  have htwo : ∀ y ∈ S, 2 * (R j ^ b)⁻¹ ≤ h y := by
    intro y hy
    exact (by linarith only [heta] : 2 * (R j ^ b)⁻¹ ≤ 3 * (R j ^ b)⁻¹).trans (hthree y hy)
  exact Q484.PositiveSection.atlasN6CutoffWeight μ x a Lip C (M j) w f
    ha hm hLip hC hw hl hf hwf (hmean htwo)
