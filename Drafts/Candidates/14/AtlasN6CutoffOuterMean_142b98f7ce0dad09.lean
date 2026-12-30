import AtlasN6CutoffBall
import JMapSevenN6MeanPolydisc
open Metric MeasureTheory Real
set_option maxHeartbeats 2400000

theorem Q484.ChartFull.atlasN6CutoffOuterMean {g : ℕ}
    (h : (Fin g → ℂ) → ℝ) (κ L ε : ℝ) (M : ℕ)
    (hk : 0 < κ) (he : 0 < ε) (hL : 0 ≤ L) (hm : 1 ≤ (M : ℝ))
    (budget : κ * L ≤ (M : ℝ) * ε)
    (hl : ∀ x y, |h x - h y| ≤ L * dist x y)
    (x : Fin g → ℂ) (hx : 4 * ε ≤ h x)
    (P V : (Fin g → ℂ) → ℂ)
    (dP : ∀ y ∈ closedBall x (κ / (M : ℝ)), 2 * ε < h y → DifferentiableAt ℂ P y)
    (dS : ∀ y ∈ closedBall x (κ / (M : ℝ)), DifferentiableAt ℂ (P - V) y) :
    (∀ y ∈ closedBall x (κ / (M : ℝ)), 3 * ε ≤ h y ∧ 2 * ε < h y ∧ DifferentiableAt ℂ V y) ∧
    volume.real (closedBall x (κ / (M : ℝ))) * ‖V x‖ ^ 2 ≤
      ∫ y in closedBall x (κ / (M : ℝ)), ‖V y‖ ^ 2 := by
  have hr : 0 < κ / (M : ℝ) := div_pos hk (zero_lt_one.trans_le hm)
  have ball := Q484.ChartFull.atlasN6CutoffBall h κ L ε M hL hm budget hl x hx
  have localV : ∀ y ∈ closedBall x (κ / (M : ℝ)),
      3 * ε ≤ h y ∧ 2 * ε < h y ∧ DifferentiableAt ℂ V y := by
    intro y hy
    have hout : 2 * ε < h y := by linarith [ball y hy]
    refine ⟨ball y hy, hout, ?_⟩
    simpa only [sub_sub_cancel] using (dP y hy hout).sub (dS y hy)
  refine ⟨localV, ?_⟩
  have vol : volume.real (closedBall x (κ / (M : ℝ))) =
      π^g * (κ / (M : ℝ))^(2*g) := by
    rw [measureReal_def, MeasureTheory.volume_pi_closedBall x hr.le]
    simp only [Complex.volume_closedBall, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le, ENNReal.coe_toReal]
    change ((κ / (M : ℝ))^2 * π)^g = _
    rw [mul_pow, ← pow_mul, mul_comm]
  rw [vol]
  exact Q484.Projection.n6MeanPolydisc x _ hr V (fun y hy => (localV y hy).2.2)
