import EarlyN5WeightedPathReadout31

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 4000000

theorem earlyN5ColumnPathReadout62 {m N : ℕ} {Y F I J : Type}
    [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J]
    (f : (Fin m → Fin N) ↪ F) (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (B : ℝ) (hb : 0 ≤ B) (ha : ∀ i k, ‖A i k‖ ≤ B) (hd : ∀ k i, ‖D k i‖ ≤ B)
    (lift : Matrix Y Y ℂ →L[ℂ] Matrix I I ℂ)
    (readout : Matrix I I ℂ →L[ℂ] ℂ) (w : J → ℂ)
    (P Q : J → Matrix (Fin m → Fin N) (Fin m → Fin N) ℂ)
    (C C' left right : Matrix I I ℂ)
    (hl : ∀ j, left.mulVec (Pi.single j (1 : ℂ)) =
      ((∑ t, w t • lift (A.submatrix id f * P t * D.submatrix f id)) + C).mulVec
        (Pi.single j (1 : ℂ)))
    (hr : ∀ j, right.mulVec (Pi.single j (1 : ℂ)) =
      ((∑ t, w t • lift (A.submatrix id f * Q t * D.submatrix f id)) + C').mulVec
        (Pi.single j (1 : ℂ))) :
    let pathCost := ∑ j, ‖w j‖ * (‖readout‖ * (‖lift‖ *
      ((Fintype.card Y : ℝ) * (N : ℝ)^m * B^2) * ‖P j - Q j‖))
    ‖readout left - readout right‖ ≤ pathCost + ‖readout‖ * ‖C - C'‖ ∧
    (C = C' → ‖readout left - readout right‖ ≤ pathCost) := by
  intro pathCost
  have eqCols (M R : Matrix I I ℂ)
      (he : ∀ j, M.mulVec (Pi.single j (1 : ℂ)) = R.mulVec (Pi.single j (1 : ℂ))) :
      M = R := by
    apply Matrix.ext
    intro i j
    have h := he j
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
    exact congrFun h i
  have both : ‖readout left - readout right‖ ≤ pathCost + ‖readout‖ * ‖C - C'‖ := by
    rw [eqCols left _ hl, eqCols right _ hr]
    simpa only [pathCost, map_add, map_sum, map_smul, smul_eq_mul] using
      earlyN5WeightedPathReadout31 f A D B hb ha hd lift readout w P Q C C'
  refine ⟨both, ?_⟩
  intro same
  simpa only [same, sub_self, norm_zero, mul_zero, add_zero] using both

end Q484.Compression
