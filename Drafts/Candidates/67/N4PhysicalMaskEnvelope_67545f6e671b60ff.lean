import N4PhysicalSamplePower

theorem Q484.Mixed.n4PhysicalMaskEnvelope :
∀ {K I V S : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
    (raw : S → Matrix I I (MvPolynomial V K)) (trim : S → Matrix I I K)
    (bad : S → Finset I) (cost : ℝ),
    let corrected := fun s => raw s * (trim s).map (MvPolynomial.C : K →+* MvPolynomial V K)
    Q484.Local.jointEnvelope (K := K) (fun z => ∃ s i j d, (corrected s i j).coeff d = z) cost →
    let cut := fun s => Matrix.of fun i j => if i ∈ bad s then (0 : MvPolynomial V K) else raw s i j
    let masked := fun s => cut s * (trim s).map (MvPolynomial.C : K →+* MvPolynomial V K)
    Q484.Local.jointEnvelope (K := K) (fun z => ∃ s i j d, (masked s i j).coeff d = z) cost ∧
    ∀ (s : S) {L : Type} [Field L] (ρ : K →+* L) (x : V → L),
      ((masked s).map (MvPolynomial.map ρ)).map (MvPolynomial.eval x) =
        Q484.MovingCompare.eraseRows (bad s)
          (((corrected s).map (MvPolynomial.map ρ)).map (MvPolynomial.eval x)) := by
  intro K I V S _ _ _ _ raw trim bad cost corrected env cut masked
  have row (s : S) (i j : I) :
      masked s i j = if i ∈ bad s then 0 else corrected s i j := by
    by_cases hi : i ∈ bad s <;> simp [masked, cut, corrected, Matrix.mul_apply, hi]
  constructor
  · obtain ⟨f, a, hf, ha, hfin, hinf, hc⟩ := env
    refine ⟨f, a, hf, ha, ?_, ?_, hc⟩
    · rintro v _ ⟨s, i, j, d, rfl⟩
      rw [row]
      by_cases hi : i ∈ bad s
      · simpa [hi] using (Real.exp_pos (f v)).le
      · rw [if_neg hi]
        exact hfin v _ ⟨s, i, j, d, rfl⟩
    · rintro v _ ⟨s, i, j, d, rfl⟩
      rw [row]
      by_cases hi : i ∈ bad s
      · simpa [hi] using (Real.exp_pos (a v)).le
      · rw [if_neg hi]
        exact hinf v _ ⟨s, i, j, d, rfl⟩
  · intro s L _ ρ x
    apply Matrix.ext
    intro i j
    by_cases hi : i ∈ bad s <;> simp [Q484.MovingCompare.eraseRows, row, hi]
