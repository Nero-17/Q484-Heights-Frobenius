import EarlyN5RectReadoutFinal25

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator

theorem earlyN5WeightedPathReadout31 {m N : ℕ} {Y F I J : Type}
    [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J]
    (f : (Fin m → Fin N) ↪ F) (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (B : ℝ) (hb : 0 ≤ B) (ha : ∀ i k, ‖A i k‖ ≤ B) (hd : ∀ k i, ‖D k i‖ ≤ B)
    (lift : Matrix Y Y ℂ →L[ℂ] Matrix I I ℂ)
    (readout : Matrix I I ℂ →L[ℂ] ℂ) (w : J → ℂ)
    (P Q : J → Matrix (Fin m → Fin N) (Fin m → Fin N) ℂ)
    (C C' : Matrix I I ℂ) :
    ‖((∑ j, w j * readout (lift (A.submatrix id f * P j * D.submatrix f id))) + readout C) -
      ((∑ j, w j * readout (lift (A.submatrix id f * Q j * D.submatrix f id))) + readout C')‖ ≤
    (∑ j, ‖w j‖ * (‖readout‖ * (‖lift‖ * ((Fintype.card Y : ℝ) * (N : ℝ)^m * B^2) *
      ‖P j - Q j‖))) + ‖readout‖ * ‖C - C'‖ := by
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← map_sub readout C C']
  refine (norm_add_le _ _).trans (add_le_add ?_ (readout.le_opNorm _))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [← mul_sub, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [add_zero, sub_zero, norm_zero] using
    earlyN5RectReadoutFinal25 f A D B hb ha hd lift readout (P j) (Q j) 0 0

end Q484.Compression
