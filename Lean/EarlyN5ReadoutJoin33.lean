import EarlyN5ReadoutMax33
import EarlyN5FrobReadout31

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator

theorem earlyN5ReadoutJoin33 {m N : ℕ} {Y F I J E : Type}
    [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J] [Fintype E]
    (f : (Fin m → Fin N) ↪ F) (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (B : ℝ) (hb : 0 ≤ B) (ha : ∀ i k, ‖A i k‖ ≤ B) (hd : ∀ k i, ‖D k i‖ ≤ B)
    (lift : Matrix Y Y ℂ →L[ℂ] Matrix I I ℂ)
    (readout : E → Matrix I I ℂ →L[ℂ] ℂ) (w : J → ℂ)
    (P Q : J → Matrix (Fin m → Fin N) (Fin m → Fin N) ℂ)
    (C C' : Matrix I I ℂ) :
    let pathCost := fun e => ∑ j, ‖w j‖ * (‖readout e‖ * (‖lift‖ *
      ((Fintype.card Y : ℝ) * (N : ℝ)^m * B^2) * ‖P j - Q j‖))
    let correctionCost := fun e => ‖readout e‖ * ‖C - C'‖
    ∃ bound : ℝ, 0 ≤ bound ∧ (∀ e, pathCost e + correctionCost e ≤ bound) ∧
      (bound = 0 ∨ ∃ e, pathCost e + correctionCost e = bound) ∧
      Real.sqrt (∑ e, ‖((∑ j, w j * readout e (lift (A.submatrix id f * P j * D.submatrix f id))) +
        readout e C) - ((∑ j, w j * readout e (lift (A.submatrix id f * Q j * D.submatrix f id))) +
        readout e C')‖ ^ 2) ≤ Real.sqrt (Fintype.card E) * bound := by
  intro pathCost correctionCost
  obtain ⟨bound, hzero, hbound, hmax⟩ := earlyN5ReadoutMax33 pathCost correctionCost
  refine ⟨bound, hzero, hbound, hmax, ?_⟩
  exact earlyN5FrobReadout31
    (fun e => (∑ j, w j * readout e (lift (A.submatrix id f * P j * D.submatrix f id))) + readout e C)
    (fun e => (∑ j, w j * readout e (lift (A.submatrix id f * Q j * D.submatrix f id))) + readout e C')
    pathCost correctionCost bound
    (fun e => earlyN5WeightedPathReadout31 f A D B hb ha hd lift (readout e) w P Q C C')
    hbound hzero

end Q484.Compression
