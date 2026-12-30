import Mathlib
open Metric MeasureTheory

theorem Q484.PositiveSection.atlasN6CutoffPushMass {X Y : Type} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    (coord : X → Y) (x : X) (a : ℝ) (M : ℕ) (w : X → ℝ) (u : Y → ℝ)
    (f : X → ℂ) (C V : ℝ) (hC : 0 ≤ C)
    (hc : AEMeasurable coord (μ.restrict (closedBall x (a / (M : ℝ)))))
    (hpush : (μ.restrict (closedBall x (a / (M : ℝ)))).map coord ≤ ENNReal.ofReal C • ν)
    (hu : Integrable (fun y => u y ^ 2) ν)
    (hV : (∫ y, u y ^ 2 ∂ν) ≤ V ^ 2)
    (hframe : ∀ y ∈ closedBall x (a / (M : ℝ)), u (coord y) = ‖f y‖ * w y ^ M) :
    IntegrableOn (fun y => (‖f y‖ * w y ^ M) ^ 2) (closedBall x (a / (M : ℝ))) μ ∧
    (∫ y in closedBall x (a / (M : ℝ)), (‖f y‖ * w y ^ M) ^ 2 ∂μ) ≤
      (Real.sqrt C * V) ^ 2 := by
  have hscale : Integrable (fun y => u y ^ 2) (ENNReal.ofReal C • ν) :=
    hu.smul_measure ENNReal.ofReal_ne_top
  have hmap := hscale.mono_measure hpush
  have heq : Set.EqOn (fun y => u (coord y) ^ 2) (fun y => (‖f y‖ * w y ^ M) ^ 2)
      (closedBall x (a / (M : ℝ))) := by
    intro y hy
    exact congrArg (fun t : ℝ => t ^ 2) (hframe y hy)
  have hlocal : IntegrableOn (fun y => u (coord y) ^ 2) (closedBall x (a / (M : ℝ))) μ :=
    hmap.comp_aemeasurable hc
  refine ⟨hlocal.congr_fun heq measurableSet_closedBall, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_closedBall heq, mul_pow, Real.sq_sqrt hC]
  calc
    _ = ∫ y, u y ^ 2 ∂((μ.restrict (closedBall x (a / (M : ℝ)))).map coord) :=
      (integral_map hc hmap.aestronglyMeasurable).symm
    _ ≤ ∫ y, u y ^ 2 ∂(ENNReal.ofReal C • ν) :=
      integral_mono_measure hpush (Filter.Eventually.of_forall fun y => sq_nonneg (u y)) hscale
    _ = C * ∫ y, u y ^ 2 ∂ν := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hV hC
