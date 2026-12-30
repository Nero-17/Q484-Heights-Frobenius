import Mathlib
open Metric MeasureTheory

theorem Q484.PositiveSection.atlasN6CutoffHaar {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [Measure.IsAddHaarMeasure μ] (g : ℕ)
    (hdim : Module.finrank ℝ X = 2 * g) (a : ℝ) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : X) (M : ℕ), 0 < M →
      1 ≤ μ.real (closedBall x (a / (M : ℝ))) * (K * (M : ℝ) ^ g) ^ 2 := by
  have hpos : 0 < μ.real (closedBall (0 : X) a) :=
    ENNReal.toReal_pos (measure_closedBall_pos μ (0 : X) ha).ne' measure_closedBall_lt_top.ne
  refine ⟨(Real.sqrt (μ.real (closedBall (0 : X) a)))⁻¹, by positivity, ?_⟩
  intro x M hM
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have scale : μ.real (closedBall x (a / (M : ℝ))) * ((M : ℝ) ^ g) ^ 2 =
      μ.real (closedBall (0 : X) a) := by
    rw [Measure.addHaar_real_closedBall' μ x (by positivity),
      Measure.addHaar_real_closedBall' μ (0 : X) ha.le, hdim, Nat.mul_comm 2 g,
      div_pow, pow_mul, pow_mul]
    field_simp
  rw [mul_pow, inv_pow, Real.sq_sqrt hpos.le, mul_left_comm, scale,
    inv_mul_cancel₀ hpos.ne']
