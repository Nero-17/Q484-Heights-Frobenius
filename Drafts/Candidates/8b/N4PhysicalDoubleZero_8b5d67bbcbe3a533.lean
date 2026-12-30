import Q484.ReceivingFull.BadRank

theorem Q484.ReceivingFull.n4PhysicalDoubleZero : ∀ {K L I : Type} [Field K] [NormedField L] [Fintype I] [DecidableEq I]
    (ρ : K →+* L) (π : Equiv.Perm I) (Z proj trim : Matrix I I K)
    (sample : Matrix I I L) (bad : Finset I) (prec : ℝ),
    (∀ i ∉ bad, ∀ j, ‖ρ (Z i j) - sample i j‖ ≤ (2 : ℝ)^(-40*prec)) →
    let original := Q484.MovingCompare.eraseRows bad (Z.map ρ)
    let replacement := Q484.MovingCompare.eraseRows bad sample
    let left := (Z * proj).map ρ
    let C := (Q484.Local.waveShear π trim).map ρ
    let E := (left - original) + replacement * (1 - C)
    (∀ i ∈ bad, ∀ j, original i j = 0 ∧ replacement i j = 0) ∧
    (∀ i j, ‖(replacement - original) i j‖ ≤ (2 : ℝ)^(-40*prec)) ∧
    E.rank ≤ (1 - proj).rank + bad.card + (1 - trim).rank ∧
    replacement * C + E - left = replacement - original := by
  intro K L I _ _ _ _ ρ π Z proj trim sample bad prec h original replacement left C E
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi j
    simp [original, replacement, Q484.MovingCompare.eraseRows, hi]
  · intro i j
    by_cases hi : i ∈ bad
    · simp only [replacement, original, Matrix.sub_apply, Q484.MovingCompare.eraseRows,
        Matrix.of_apply, ite_eq_left hi, sub_self, norm_zero]
      positivity
    · rw [Matrix.sub_apply, norm_sub_rev]
      simpa only [original, replacement, Q484.MovingCompare.eraseRows, Matrix.of_apply,
        ite_eq_right hi, Matrix.map_apply] using h i hi j
  · have hr : (left - Z.map ρ).rank ≤ (1 - proj).rank := by
      apply (Q484.General.mapped_difference_rank ρ (Z * proj) Z).trans
      rw [show Z * proj - Z = (-Z) * (1 - proj) by rw [neg_mul, mul_sub, mul_one, neg_sub]]
      exact Matrix.rank_mul_le_right _ _
    apply (Q484.ReceivingFull.bad_rank_extra ρ π (Z * proj) trim original replacement
      (left - Z.map ρ) bad ?_).trans (Nat.add_le_add (Nat.add_le_add hr le_rfl) le_rfl)
    intro i hi j
    simp only [left, original, Matrix.sub_apply, Matrix.map_apply,
      Q484.MovingCompare.eraseRows, Matrix.of_apply, ite_eq_right hi]
  · dsimp only [E]
    rw [mul_sub, mul_one]
    abel
