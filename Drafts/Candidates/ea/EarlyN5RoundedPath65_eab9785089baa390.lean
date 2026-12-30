import EarlyN5CoordinateLoss47

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5RoundedPath65 {X L : Type} [Fintype X] [DecidableEq X] {s n : ℕ}
    (r : Fin s → ℕ) (digitsOf : Fin s → ℤ → List L)
    (letter : Bool → L → Matrix X X ℂ)
    (weight : Fin s → Bool → ℕ → ℂ) (correction : Fin s → Bool → Matrix X X ℂ)
    (K : ℕ) (M loss error : ℝ) (hk : 1 ≤ K) (hm : 1 ≤ M) (hl : 0 ≤ loss) (he : 0 ≤ error)
    (hlen : ∀ i t, t ∈ Finset.range (2*n+1) →
      (digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n t)).length ≤ K)
    (hu : ∀ b l, ‖letter b l‖ ≤ M)
    (hd : ∀ l, ‖letter false l - letter true l‖ ≤ loss * error)
    (hc : ∀ i b, ‖correction i b‖ ≤ M)
    (hw : ∀ i b t, t ∈ Finset.range (2*n+1) → ‖weight i b t‖ ≤ 2) :
    let p := List.ofFn (fun j : Fin s => j.rev)
    let factor := fun (z : Fin s → Bool) (b : Bool) (choice : Fin p.length → Option (↥(Finset.range (2*n+1))))
        (j : Fin p.length) =>
      (choice j).elim (1 : ℂ) (fun t => weight (p.get j) (z (p.get j)) t.val) •
      (choice j).elim (correction (p.get j) (z (p.get j))) (fun t =>
        ((digitsOf (p.get j) ((2 : ℤ)^(r (p.get j)) * Q484.Smooth.kernelFreq n t.val)).map
          (letter b)).prod)
    (∀ z b c j, ‖factor z b c j‖ ≤ 2*M^K) ∧
    (∀ z c j, ‖factor z false c j - factor z true c j‖ ≤ (2*((K : ℝ)*M^K*loss))*error) ∧
    ∀ z c, ‖(List.ofFn (factor z false c)).prod - (List.ofFn (factor z true c)).prod‖ ≤
      ((s : ℝ)*(2*M^K)^s*(2*((K : ℝ)*M^K*loss)))*error := by
  classical
  intro p factor
  have telescope (M loss : ℝ) (hm : 1 ≤ M) (hl : 0 ≤ loss) :
      ∀ t : ℕ, ∀ u v : Fin t → Matrix X X ℂ,
      (∀ i, ‖u i‖ ≤ M) → (∀ i, ‖v i‖ ≤ M) → (∀ i, ‖u i - v i‖ ≤ loss * error) →
      ‖(List.ofFn u).prod‖ ≤ M^t ∧
      ‖(List.ofFn u).prod - (List.ofFn v).prod‖ ≤ ((t : ℝ) * M^t * loss) * error := by
    have hm0 : 0 ≤ M := zero_le_one.trans hm
    have aux : ∀ t : ℕ, ∀ u v : Fin t → Matrix X X ℂ,
        (∀ i, ‖u i‖ ≤ M) → (∀ i, ‖v i‖ ≤ M) → (∀ i, ‖u i - v i‖ ≤ loss * error) →
        ‖(List.ofFn u).prod‖ ≤ M^t ∧
        ‖(List.ofFn u).prod - (List.ofFn v).prod‖ ≤ ((t : ℝ) * M^t * loss) * error := by
      intro t
      induction t with
      | zero =>
        intro u v _ _ _
        have hone := Matrix.l2_opNorm_conjTranspose_mul_self
          (1 : Matrix X X ℂ)
        rw [Matrix.conjTranspose_one, Matrix.one_mul] at hone
        simp only [List.ofFn_zero, List.prod_nil, pow_zero, sub_self, norm_zero,
          Nat.cast_zero, zero_mul, le_refl, and_true]
        nlinarith
      | succ t ih =>
        intro u v hu hv hd
        obtain ⟨hu', hd'⟩ := ih (fun i => u i.succ) (fun i => v i.succ)
          (fun i => hu i.succ) (fun i => hv i.succ) (fun i => hd i.succ)
        simp only [List.ofFn_succ, List.prod_cons, pow_succ']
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
    exact aux
  have hm0 : 0 ≤ M := zero_le_one.trans hm
  have word (w : List L) (h : w.length ≤ K) (b : Bool) :
      ‖(w.map (letter b)).prod‖ ≤ M^K ∧
      ‖(w.map (letter false)).prod - (w.map (letter true)).prod‖ ≤ ((K : ℝ)*M^K*loss)*error := by
    have a := telescope M loss hm hl w.length (fun i => letter false (w.get i))
      (fun i => letter true (w.get i)) (fun i => hu _ _) (fun i => hu _ _) (fun i => hd _)
    have u := telescope M loss hm hl w.length (fun i => letter b (w.get i))
      (fun i => letter b (w.get i)) (fun i => hu _ _) (fun i => hu _ _)
      (fun i => by rw [sub_self, norm_zero]; positivity)
    have eq (b : Bool) : List.ofFn (fun i : Fin w.length => letter b (w.get i)) = w.map (letter b) := by
      rw [← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
    rw [eq, eq] at a
    rw [eq] at u
    exact ⟨u.1.trans (pow_le_pow_right₀ hm h), a.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.mpr h)
        (pow_le_pow_right₀ hm h) (by positivity) (by positivity)) hl) he)⟩
  have hM : 1 ≤ 2*M^K := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hm)
  have bounded : ∀ z b c j, ‖factor z b c j‖ ≤ 2*M^K := by
    intro z b c j
    unfold factor
    cases h : c j with
    | none =>
      simp only [Option.elim_none, one_smul]
      exact (hc _ _).trans ((show M ≤ M^K by simpa using pow_le_pow_right₀ hm hk).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num)))
    | some t =>
      simp only [Option.elim_some, norm_smul]
      exact mul_le_mul (hw _ _ _ t.property) (word _ (hlen _ _ t.property) b).1
        (norm_nonneg _) (by norm_num)
  have changed : ∀ z c j, ‖factor z false c j - factor z true c j‖ ≤
      (2*((K : ℝ)*M^K*loss))*error := by
    intro z c j
    unfold factor
    cases h : c j with
    | none => simp only [Option.elim_none, sub_self, norm_zero]; positivity
    | some t =>
      simp only [Option.elim_some, ← smul_sub, norm_smul]
      rw [mul_assoc (2 : ℝ)]
      exact mul_le_mul (hw _ _ _ t.property) (word _ (hlen _ _ t.property) false).2
        (norm_nonneg _) (by norm_num)
  refine ⟨bounded, changed, ?_⟩
  intro z c
  have h := (telescope _ _ hM (show 0 ≤ 2*((K : ℝ)*M^K*loss) by positivity) p.length
    (factor z false c) (factor z true c) (bounded z false c) (bounded z true c) (changed z c)).2
  simpa only [show p.length = s by simp [p]] using h

end Q484.Compression
