import EarlyN5DigitsReadout40

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5CoordinateLoss47 {k N s n : ℕ} {Y F E L : Type}
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (f : (Fin k → Fin N) ↪ F) (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (B : ℝ) (hb : 0 ≤ B) (ha : ∀ i k, ‖A i k‖ ≤ B) (hd : ∀ k i, ‖D k i‖ ≤ B)
    (row col : E → Y)
    (r : Fin s → ℕ) (z : Fin s → Bool) (digitsOf : Fin s → ℤ → List L)
    (letter : Bool → L → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (correction : Bool → Fin s → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    let p := List.ofFn (fun j : Fin s => j.rev)
    let paths := fun (b : Bool) (choice : Fin p.length → Option (↥(Finset.range (2*n+1)))) =>
      (List.ofFn (fun j =>
        (choice j).elim (1 : ℂ) (fun a => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a.val
          (Q484.Smooth.cosineMass n) (z (p.get j))) •
        (choice j).elim (correction b (p.get j)) (fun a =>
          ((digitsOf (p.get j) ((2 : ℤ)^(r (p.get j)) * Q484.Smooth.kernelFreq n a.val)).map
            (letter b)).prod))).prod
    Real.sqrt (∑ e : E, ‖(A.submatrix id f * (∑ j, paths false j) * D.submatrix f id) (row e) (col e) -
      (A.submatrix id f * (∑ j, paths true j) * D.submatrix f id) (row e) (col e)‖ ^ 2) ≤
      Real.sqrt (Fintype.card E) * (((Fintype.card Y : ℝ) * (N : ℝ)^k * B^2) *
        ∑ j, ‖paths false j - paths true j‖) := by
  classical
  intro p paths
  have coord (e : E) : ∃ g : Matrix Y Y ℂ →L[ℂ] ℂ,
      (∀ M, g M = M (row e) (col e)) ∧ ‖g‖ ≤ 1 := by
    let l : Matrix Y Y ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun M => M (row e) (col e)
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have bound : ∀ M, ‖l M‖ ≤ 1 * ‖M‖ := by
      intro M
      let x : EuclideanSpace ℂ Y := WithLp.toLp 2 (Pi.single (col e) (1 : ℂ))
      have hh := (PiLp.norm_apply_le ((EuclideanSpace.equiv Y ℂ).symm
        (M.mulVec x)) (row e)).trans (M.l2_opNorm_mulVec x)
      change ‖(M.mulVec (Pi.single (col e) (1 : ℂ))) (row e)‖ ≤ ‖M‖ * ‖x‖ at hh
      rw [Matrix.mulVec_single_one] at hh
      change ‖M (row e) (col e)‖ ≤ 1 * ‖M‖
      simpa [x] using hh
    exact ⟨l.mkContinuous 1 bound, fun _ => rfl, l.mkContinuous_norm_le zero_le_one bound⟩
  choose readout heval hnorm using coord
  obtain ⟨bound, _, _, hmax, hread⟩ :=
    earlyN5DigitsReadout40 (n := n) f A D B hb ha hd readout r z digitsOf letter correction
  simp only [heval] at hread
  refine hread.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rcases hmax with hzero | ⟨e, he⟩
  · rw [hzero]
    positivity
  · rw [← he, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hid : ‖ContinuousLinearMap.id ℂ (Matrix Y Y ℂ)‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    apply le_trans (mul_le_of_le_one_left (by positivity) (hnorm e))
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) hid) (norm_nonneg _)

end Q484.Compression
