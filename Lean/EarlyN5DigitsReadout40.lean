import EarlyN5ReadoutJoin33
import Q484.Smooth.FourierTest
import Q484.Smooth.Kernel

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5DigitsReadout40 {m N s n : ℕ} {Y F E L : Type}
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (f : (Fin m → Fin N) ↪ F) (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (B : ℝ) (hb : 0 ≤ B) (ha : ∀ i k, ‖A i k‖ ≤ B) (hd : ∀ k i, ‖D k i‖ ≤ B)
    (readout : E → Matrix Y Y ℂ →L[ℂ] ℂ)
    (r : Fin s → ℕ) (z : Fin s → Bool) (digitsOf : Fin s → ℤ → List L)
    (letter : Bool → L → Matrix (Fin m → Fin N) (Fin m → Fin N) ℂ)
    (correction : Bool → Fin s → Matrix (Fin m → Fin N) (Fin m → Fin N) ℂ) :
    let p := List.ofFn (fun j : Fin s => j.rev)
    let paths := fun (b : Bool) (choice : Fin p.length → Option (↥(Finset.range (2*n+1)))) =>
      (List.ofFn (fun j =>
        (choice j).elim (1 : ℂ) (fun a => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a.val
          (Q484.Smooth.cosineMass n) (z (p.get j))) •
        (choice j).elim (correction b (p.get j)) (fun a =>
          ((digitsOf (p.get j) ((2 : ℤ)^(r (p.get j)) * Q484.Smooth.kernelFreq n a.val)).map
            (letter b)).prod))).prod
    let cost := fun e => ∑ j, ‖readout e‖ * (‖ContinuousLinearMap.id ℂ (Matrix Y Y ℂ)‖ *
      ((Fintype.card Y : ℝ) * (N : ℝ)^m * B^2) * ‖paths false j - paths true j‖)
    ∃ bound : ℝ, 0 ≤ bound ∧ (∀ e, cost e ≤ bound) ∧
      (bound = 0 ∨ ∃ e, cost e = bound) ∧
      Real.sqrt (∑ e, ‖readout e (A.submatrix id f * (∑ j, paths false j) * D.submatrix f id) -
        readout e (A.submatrix id f * (∑ j, paths true j) * D.submatrix f id)‖ ^ 2) ≤
        Real.sqrt (Fintype.card E) * bound := by
  classical
  intro p paths cost
  have h := earlyN5ReadoutJoin33 f A D B hb ha hd
    (ContinuousLinearMap.id ℂ (Matrix Y Y ℂ)) readout (fun _ => (1 : ℂ))
    (paths false) (paths true) 0 0
  simpa only [cost, norm_one, one_mul, sub_zero, norm_zero, mul_zero, add_zero,
    ContinuousLinearMap.id_apply, map_zero, Matrix.mul_sum, Matrix.sum_mul, map_sum] using h

end Q484.Compression
