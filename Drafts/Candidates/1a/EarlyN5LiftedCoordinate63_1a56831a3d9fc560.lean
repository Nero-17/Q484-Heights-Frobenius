import EarlyN5WeightedPathReadout31

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 6000000

theorem earlyN5LiftedCoordinate63 {m N : ℕ} {Y F I J E : Type}
    [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J] [Fintype E]
    (f : (Fin m → Fin N) ↪ F) (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (B : ℝ) (hb : 0 ≤ B) (ha : ∀ i k, ‖A i k‖ ≤ B) (hd : ∀ k i, ‖D k i‖ ≤ B)
    (lift : Matrix Y Y ℂ →L[ℂ] Matrix I I ℂ)
    (row col : E → I) (w : J → ℂ)
    (P Q : J → Matrix (Fin m → Fin N) (Fin m → Fin N) ℂ)
    (C C' : Matrix I I ℂ) :
    let output := fun R : J → Matrix (Fin m → Fin N) (Fin m → Fin N) ℂ =>
      ∑ j, w j • lift (A.submatrix id f * R j * D.submatrix f id)
    Real.sqrt (∑ e : E, ‖(output P + C) (row e) (col e) -
      (output Q + C') (row e) (col e)‖ ^ 2) ≤
      Real.sqrt (Fintype.card E) * ((∑ j, ‖w j‖ *
        (‖lift‖ * ((Fintype.card Y : ℝ) * (N : ℝ)^m * B^2) * ‖P j - Q j‖)) + ‖C - C'‖) := by
  classical
  intro output
  let cost := (∑ j, ‖w j‖ *
    (‖lift‖ * ((Fintype.card Y : ℝ) * (N : ℝ)^m * B^2) * ‖P j - Q j‖)) + ‖C - C'‖
  have hcost : 0 ≤ cost := by unfold cost; positivity
  have step (e : E) : ‖(output P + C) (row e) (col e) -
      (output Q + C') (row e) (col e)‖ ≤ cost := by
    let l : Matrix I I ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun M => M (row e) (col e)
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have bound : ∀ M, ‖l M‖ ≤ 1 * ‖M‖ := by
      intro M
      let x : EuclideanSpace ℂ I := WithLp.toLp 2 (Pi.single (col e) (1 : ℂ))
      have hh := (PiLp.norm_apply_le ((EuclideanSpace.equiv I ℂ).symm
        (M.mulVec x)) (row e)).trans (M.l2_opNorm_mulVec x)
      change ‖(M.mulVec (Pi.single (col e) (1 : ℂ))) (row e)‖ ≤ ‖M‖ * ‖x‖ at hh
      rw [Matrix.mulVec_single_one] at hh
      change ‖M (row e) (col e)‖ ≤ 1 * ‖M‖
      simpa [x] using hh
    let g := l.mkContinuous 1 bound
    have hg : ‖g‖ ≤ 1 := l.mkContinuous_norm_le zero_le_one bound
    change ‖g (output P + C) - g (output Q + C')‖ ≤ cost
    simp only [output, map_add, map_sum, map_smul, smul_eq_mul]
    refine (earlyN5WeightedPathReadout31 f A D B hb ha hd lift g w P Q C C').trans ?_
    unfold cost
    refine add_le_add (Finset.sum_le_sum ?_) ?_
    · intro j _
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hg) (norm_nonneg _)
    · exact mul_le_of_le_one_left (norm_nonneg _) hg
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum (fun e _ =>
    pow_le_pow_left₀ (norm_nonneg _) (step e) 2))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hcost]
  exact le_rfl

end Q484.Compression
