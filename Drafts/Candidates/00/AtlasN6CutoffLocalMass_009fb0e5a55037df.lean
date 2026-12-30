import Mathlib
open Metric MeasureTheory

theorem Q484.PositiveSection.atlasN6CutoffLocalMass {X : Type} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    (x : X) (a : ℝ) (M : ℕ) (w u : X → ℝ) (f : X → ℂ) (V : ℝ)
    (hu : Integrable (fun y => u y ^ 2) μ)
    (hV : (∫ y, u y ^ 2 ∂μ) ≤ V ^ 2)
    (hframe : ∀ y ∈ closedBall x (a / (M : ℝ)), u y = ‖f y‖ * w y ^ M) :
    IntegrableOn (fun y => (‖f y‖ * w y ^ M) ^ 2) (closedBall x (a / (M : ℝ))) μ ∧
    (∫ y in closedBall x (a / (M : ℝ)), (‖f y‖ * w y ^ M) ^ 2 ∂μ) ≤ V ^ 2 := by
  have heq : Set.EqOn (fun y => u y ^ 2) (fun y => (‖f y‖ * w y ^ M) ^ 2)
      (closedBall x (a / (M : ℝ))) := by
    intro y hy
    exact congrArg (fun t : ℝ => t ^ 2) (hframe y hy)
  refine ⟨hu.integrableOn.congr_fun heq measurableSet_closedBall, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_closedBall heq]
  exact (setIntegral_le_integral hu (Filter.Eventually.of_forall fun y => sq_nonneg (u y))).trans hV
