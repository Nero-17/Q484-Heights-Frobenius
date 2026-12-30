import EarlyN5CoordinateLoss47

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5FirstAbsorb57 {k N s n d₀ : ℕ} {Y F L : Type} [Fintype Y] [DecidableEq Y]
    (f : (Fin k → Fin N) ↪ F) (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (B : ℝ) (hb : 0 ≤ B) (ha : ∀ i k, ‖A i k‖ ≤ B) (hd : ∀ k i, ‖D k i‖ ≤ B)
    (row col : ((Fin s → Bool) × Fin d₀) → Y)
    (r : Fin s → ℕ) (digitsOf : Fin s → ℤ → List L)
    (letter : Bool → L → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (correction : Bool → Fin s → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (loss error a : ℝ) (hl : 0 ≤ loss) (herr : 0 ≤ error) :
    let p := List.ofFn (fun j : Fin s => j.rev)
    let paths := fun (z : Fin s → Bool) (b : Bool) (choice : Fin p.length → Option (↥(Finset.range (2*n+1)))) =>
      (List.ofFn (fun j =>
        (choice j).elim (1 : ℂ) (fun t => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n t.val
          (Q484.Smooth.cosineMass n) (z (p.get j))) •
        (choice j).elim (correction b (p.get j)) (fun t =>
          ((digitsOf (p.get j) ((2 : ℤ)^(r (p.get j)) * Q484.Smooth.kernelFreq n t.val)).map
            (letter b)).prod))).prod
    let I := (Fin s → Bool) × Fin d₀
    let total := Real.sqrt (∑ z : Fin s → Bool, ∑ e : I × I,
      ‖(A.submatrix id f * (∑ j, paths z false j) * D.submatrix f id) (row e.1) (col e.2) -
        (A.submatrix id f * (∑ j, paths z true j) * D.submatrix f id) (row e.1) (col e.2)‖ ^ 2)
    (∀ z j, ‖paths z false j - paths z true j‖ ≤ loss * error) →
    Real.sqrt (↑(2^s : ℕ) : ℝ) * (Real.sqrt (↑((2^s*d₀)*(2^s*d₀) : ℕ) : ℝ) *
      (((Fintype.card Y : ℝ) * (N : ℝ)^k * B^2) * ((↑((2*n+1+1)^s : ℕ) : ℝ) * loss))) ≤ (2 : ℝ)^a →
    total ≤ (2 : ℝ)^a * error ∧
    ∀ P R distance perturbation : ℝ, 0 ≤ P → 2 ≤ R → a + 2 ≤ P →
      distance ≤ (2 : ℝ)^(-2*P) → perturbation ≤ (2 : ℝ)^(-2*P) →
      error ≤ distance + perturbation + (2 : ℝ)^(-(P*R)) → total ≤ (2 : ℝ)^(-P) := by
  classical
  intro p paths I total hp hbudget
  let bound := Real.sqrt (↑((2^s*d₀)*(2^s*d₀) : ℕ) : ℝ) *
    (((Fintype.card Y : ℝ) * (N : ℝ)^k * B^2) * ((↑((2*n+1+1)^s : ℕ) : ℝ) * loss))
  have hbound : 0 ≤ bound := by unfold bound; positivity
  have htotal : total ≤ (2 : ℝ)^a * error := by
    have hc : Fintype.card (I × I) = (2^s*d₀)*(2^s*d₀) := by simp [I, Fintype.card_fun]
    have hz : Fintype.card (Fin s → Bool) = 2^s := by simp [Fintype.card_fun]
    have hw : Fintype.card (Fin p.length → Option (↥(Finset.range (2*n+1)))) =
        (2*n+1+1)^s := by simp [p, Fintype.card_fun]
    unfold total
    refine le_trans (b := Real.sqrt (∑ _z : Fin s → Bool, (bound * error)^2)) ?_ ?_
    · apply Real.sqrt_le_sqrt
      refine Finset.sum_le_sum ?_
      intro z _
      apply (Real.sqrt_le_iff.mp (show Real.sqrt _ ≤ bound * error from ?_)).2
      have h := earlyN5CoordinateLoss47 (n := n) f A D B hb ha hd
        (fun e : I × I => row e.1) (fun e : I × I => col e.2) r z digitsOf letter correction
      dsimp only at h
      rw [hc] at h
      have hs : (∑ j, ‖paths z false j - paths z true j‖) ≤
          (↑((2*n+1+1)^s : ℕ) : ℝ) * loss * error := by
        refine le_trans (Finset.sum_le_sum (fun j _ => hp z j)) ?_
        rw [Finset.sum_const, Finset.card_univ, hw, nsmul_eq_mul, mul_assoc]
      refine h.trans ?_
      unfold bound
      rw [mul_assoc (Real.sqrt _) _ error, mul_assoc _ _ error]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity)) (Real.sqrt_nonneg _)
    · rw [Finset.sum_const, Finset.card_univ, hz, nsmul_eq_mul,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hbudget herr
  refine ⟨htotal, ?_⟩
  intro P R distance perturbation hP hR hscale hdist hpert he
  have hloc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (show -(P*R) ≤ -2*P by nlinarith)
  have he' : error ≤ (2 : ℝ)^((2 : ℝ) + -2*P) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_two]
    have hpos : 0 < (2 : ℝ)^(-2*P) := by positivity
    linarith
  refine htotal.trans ((mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ (2 : ℝ)^a)).trans ?_)
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end Q484.Compression
