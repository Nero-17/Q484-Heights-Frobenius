import Mathlib
open Metric MeasureTheory

theorem Q484.PositiveSection.atlasN6CutoffCenterIntegrable {g : ℕ}
    (x : Fin g → ℂ) (a : ℝ) (M : ℕ) (w : (Fin g → ℂ) → ℝ)
    (P V : (Fin g → ℂ) → ℂ) :
    let S := closedBall x (a / (M : ℝ))
    ContinuousOn V S → ContinuousOn (fun y => P y - V y) S → ContinuousOn w S →
    IntegrableOn (fun y => ‖V y‖ ^ 2) S volume ∧
    IntegrableOn (fun y => (‖V y‖ * w y ^ M) ^ 2) S volume ∧
    IntegrableOn (fun y => ‖P y - V y‖ ^ 2) S volume ∧
    IntegrableOn (fun y => (‖P y - V y‖ * w y ^ M) ^ 2) S volume := by
  intro S hv hs hw
  have hc : IsCompact S := isCompact_closedBall _ _
  exact ⟨(hv.norm.pow 2).integrableOn_compact hc,
    ((hv.norm.mul (hw.pow M)).pow 2).integrableOn_compact hc,
    (hs.norm.pow 2).integrableOn_compact hc,
    ((hs.norm.mul (hw.pow M)).pow 2).integrableOn_compact hc⟩
