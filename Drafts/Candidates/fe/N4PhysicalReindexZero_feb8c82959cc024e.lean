import Q484.MixedFull.SampleTransport
import Q484.MovingCompare.RowSplit

theorem Q484.Mixed.n4PhysicalReindexZero :
∀ {F L I Y V : Type} [Field F] [NormedField L] [Fintype I] [Fintype Y]
    [DecidableEq I] [DecidableEq Y] (e : I ≃ Y) (π : Equiv.Perm Y)
    (raw : Matrix Y Y (MvPolynomial V F)) (Z trim : Matrix Y Y F)
    (ρ : F →+* L) (point : V → L) (bad : Finset Y) (H prec : ℝ),
    let sample := ((Q484.Local.waveShear π raw).map (MvPolynomial.map ρ)).map (MvPolynomial.eval point)
    (∀ i ∉ bad, ∀ j, ‖ρ (Z i j) - sample i j‖ ≤ (2:ℝ)^(-40*prec)) →
    (∀ i j, ‖(sample * (Q484.Local.waveShear π trim).map ρ) i j‖ ≤ (2:ℝ)^H) →
    let perm := (e.trans π).trans e.symm
    let sample' := ((Q484.Local.waveShear perm (raw.submatrix e e)).map (MvPolynomial.map ρ)).map (MvPolynomial.eval point)
    let bad' := bad.map e.symm.toEmbedding
    let original := Q484.MovingCompare.eraseRows bad' ((Z.submatrix e e).map ρ)
    let cut := Q484.MovingCompare.eraseRows bad' sample'
    let C := (Q484.Local.waveShear perm (trim.submatrix e e)).map ρ
    bad'.card = bad.card ∧
    (∀ i, i ∈ bad' ↔ e i ∈ bad) ∧
    (∀ i ∈ bad', ∀ j, original i j = 0 ∧ cut i j = 0) ∧
    ((Z.submatrix e e).map ρ - original).rank ≤ bad.card ∧
    (∀ i j, ‖(original - cut) i j‖ ≤ (2:ℝ)^(-40*prec)) ∧
    cut * C = Q484.MovingCompare.eraseRows bad' (sample' * C) ∧
    (∀ i j, ‖(cut * C) i j‖ ≤ (2:ℝ)^H) ∧
    (sample' * C - cut * C).rank ≤ bad.card := by
  intro F L I Y V _ _ _ _ _ _ e π raw Z trim ρ point bad H prec sample ht hc
    perm sample' bad' original cut C
  have card : bad'.card = bad.card := Finset.card_map e.symm.toEmbedding
  have mem (i : I) : i ∈ bad' ↔ e i ∈ bad := by
    change i ∈ bad.map e.symm.toEmbedding ↔ _
    rw [Finset.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hi
      exact ⟨e i, hi, e.symm_apply_apply i⟩
  have hs : sample' = sample.submatrix e e :=
    Q484.Mixed.sampleTransport e π raw ρ point
  have hm : sample' * C = (sample * (Q484.Local.waveShear π trim).map ρ).submatrix e e :=
    Q484.Mixed.sampleTransport_mul e π raw trim ρ point
  have prod : cut * C = Q484.MovingCompare.eraseRows bad' (sample' * C) := by
    ext i j
    by_cases hi : i ∈ bad' <;>
      simp [Matrix.mul_apply, cut, Q484.MovingCompare.eraseRows, hi]
  refine ⟨card, mem, ?_, ?_, ?_, prod, ?_, ?_⟩
  · intro i hi j
    simp [original, cut, Q484.MovingCompare.eraseRows, hi]
  · apply le_trans _ card.le
    apply Q484.MovingCompare.rank_rows bad'
    intro i hi j
    simp [original, Q484.MovingCompare.eraseRows, hi]
  · intro i j
    by_cases hi : i ∈ bad'
    · simp only [Matrix.sub_apply, original, cut, Q484.MovingCompare.eraseRows,
        Matrix.of_apply, ite_eq_left hi, sub_self, norm_zero]
      positivity
    · have h := ht (e i) (mt (mem i).mpr hi) (e j)
      simp only [Matrix.sub_apply, original, cut, Q484.MovingCompare.eraseRows,
        Matrix.of_apply, ite_eq_right hi, hs]
      exact h
  · intro i j
    rw [prod, hm]
    by_cases hi : i ∈ bad'
    · simp only [Q484.MovingCompare.eraseRows, Matrix.of_apply, ite_eq_left hi, norm_zero]
      positivity
    · simp only [Q484.MovingCompare.eraseRows, Matrix.of_apply, ite_eq_right hi]
      exact hc (e i) (e j)
  · rw [prod]
    apply le_trans _ card.le
    apply Q484.MovingCompare.rank_rows bad'
    intro i hi j
    simp [Q484.MovingCompare.eraseRows, hi]
