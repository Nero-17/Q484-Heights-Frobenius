import EarlyN5CoordinateLoss47

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5PathTelescope60 {k N s n : ℕ} {L : Type}
    (r : Fin s → ℕ) (digitsOf : Fin s → ℤ → List L)
    (letter : Bool → L → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (correction : Bool → Fin s → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (M loss error : ℝ) (hm : 1 ≤ M) (hl : 0 ≤ loss) (he : 0 ≤ error) :
    let p := List.ofFn (fun j : Fin s => j.rev)
    let factor := fun (z : Fin s → Bool) (b : Bool) (choice : Fin p.length → Option (↥(Finset.range (2*n+1))))
        (j : Fin p.length) =>
      (choice j).elim (1 : ℂ) (fun t => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n t.val
        (Q484.Smooth.cosineMass n) (z (p.get j))) •
      (choice j).elim (correction b (p.get j)) (fun t =>
        ((digitsOf (p.get j) ((2 : ℤ)^(r (p.get j)) * Q484.Smooth.kernelFreq n t.val)).map
          (letter b)).prod)
    (∀ z b c j, ‖factor z b c j‖ ≤ M) →
    (∀ z c j, ‖factor z false c j - factor z true c j‖ ≤ loss * error) →
    ∀ z c, ‖(List.ofFn (factor z false c)).prod - (List.ofFn (factor z true c)).prod‖ ≤
      ((s : ℝ) * M^s * loss) * error := by
  classical
  intro p factor hnorm hstep z c
  have hm0 : 0 ≤ M := zero_le_one.trans hm
  have aux : ∀ t : ℕ, ∀ u v : Fin t → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ,
      (∀ i, ‖u i‖ ≤ M) → (∀ i, ‖v i‖ ≤ M) → (∀ i, ‖u i - v i‖ ≤ loss * error) →
      ‖(List.ofFn u).prod‖ ≤ M^t ∧
      ‖(List.ofFn u).prod - (List.ofFn v).prod‖ ≤ ((t : ℝ) * M^t * loss) * error := by
    intro t
    induction t with
    | zero =>
      intro u v _ _ _
      have hone := Matrix.l2_opNorm_conjTranspose_mul_self
        (1 : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
      rw [Matrix.conjTranspose_one, Matrix.one_mul] at hone
      simp only [List.ofFn_zero, List.prod_nil, pow_zero, sub_self, norm_zero,
        Nat.cast_zero, zero_mul, le_refl, and_true]
      nlinarith
    | succ t ih =>
      intro u v hu hv hd
      obtain ⟨hu', hd'⟩ := ih (fun i => u i.succ) (fun i => v i.succ)
        (fun i => hu i.succ) (fun i => hv i.succ) (fun i => hd i.succ)
      rw [List.ofFn_succ u, List.ofFn_succ v, List.prod_cons, List.prod_cons, pow_succ']
      refine ⟨(norm_mul_le _ _).trans (mul_le_mul (hu 0) hu' (norm_nonneg _) hm0), ?_⟩
      let x := (List.ofFn (fun i : Fin t => u i.succ)).prod
      let y := (List.ofFn (fun i : Fin t => v i.succ)).prod
      change ‖u 0 * x - v 0 * y‖ ≤ _
      rw [show u 0 * x - v 0 * y = (u 0 - v 0) * x + v 0 * (x - y) by
        rw [sub_mul, mul_sub, sub_add_sub_cancel]]
      refine (norm_add_le _ _).trans ((add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul (hd 0) hu' (norm_nonneg _) (by positivity)))
        ((norm_mul_le _ _).trans (mul_le_mul (hv 0) hd' (norm_nonneg _) hm0))).trans ?_)
      rw [Nat.cast_succ]
      have h := mul_le_mul_of_nonneg_left hm (show 0 ≤ loss * error * M^t by positivity)
      linarith
  have h := (aux p.length (factor z false c) (factor z true c)
    (hnorm z false c) (hnorm z true c) (hstep z c)).2
  simpa only [show p.length = s by simp [p]] using h

end Q484.Compression
