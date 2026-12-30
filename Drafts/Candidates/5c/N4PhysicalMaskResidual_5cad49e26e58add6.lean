import Q484.MixedFull.DeletedRows
import Q484.Local.WholeRank

theorem Q484.Mixed.n4PhysicalMaskResidual :
∀ {K L I : Type} [Field K] [NormedField L] [Fintype I] [DecidableEq I]
    (ρ : K →+* L) (π : Equiv.Perm I) (Z proj trim : Matrix I I K)
    (sample : Matrix I I L) (bad : Finset I) (prec : ℝ),
    (∀ i ∉ bad, ∀ j, ‖ρ (Z i j) - sample i j‖ ≤ (2 : ℝ)^(-40*prec)) →
    let O := Q484.MovingCompare.eraseRows bad (Z.map ρ)
    let D := Q484.MovingCompare.eraseRows bad sample
    let left := (Z * proj).map ρ
    let C := (Q484.Local.waveShear π trim).map ρ
    let E := left - O + D * (1 - C)
    let original := O + (sample - D)
    let residual := left - original + sample * (1 - C)
    (Z.map ρ - original).rank ≤ bad.card ∧
    original - sample = O - D ∧
    (∀ i j, ‖(original - sample) i j‖ ≤ (2 : ℝ)^(-40*prec)) ∧
    residual = E - (sample - D) * C ∧
    residual.rank ≤ bad.card + (1 - proj).rank + (1 - trim).rank ∧
    sample * C + residual - left = D - O := by
  intro K L I _ _ _ _ ρ π Z proj trim sample bad prec h O D left C E original residual
  have hu : (Z.map ρ - original).rank ≤ bad.card := by
    apply Q484.ReceivingFull.bad_rows ρ Z original bad
    intro i hi j
    simp [original, O, D, Q484.MovingCompare.eraseRows, hi]
  have he : original - sample = O - D := by
    unfold original
    abel
  refine ⟨hu, he, ?_, ?_, Q484.Local.whole_both_rank ρ π Z proj trim original sample bad.card hu, ?_⟩
  · intro i j
    rw [he]
    by_cases hi : i ∈ bad
    · simpa [O, D, Q484.MovingCompare.eraseRows, hi] using
        (show (0 : ℝ) ≤ (2 : ℝ)^(-40*prec) by positivity)
    · simpa [O, D, Q484.MovingCompare.eraseRows, hi] using h i hi j
  · unfold residual E original
    simp only [mul_sub, mul_one, sub_mul]
    abel
  · unfold residual original
    rw [mul_sub, mul_one]
    abel
