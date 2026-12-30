import Q484.Local.WaveShear

theorem Q484.Mixed.u10NodeDoubleMask :
open scoped Classical in
∀ {F L G D V W X : Type} [Field F] [NormedField L] [Fintype G] [Fintype D]
    (Φ : V → Equiv.Perm G) (π : V → Equiv.Perm (D × G))
    (hπ : ∀ v i, (π v i).2 = Φ v i.2)
    (accept : V → G → Prop) (unused : G → Prop)
    (bad deleted : V → Finset (D × G)) (q rem : ℕ) (hq : 0 < q)
    (hb : ∀ v, (bad v).card ≤ Fintype.card (D × G) / q)
    (hpole : ∀ v i, i ∈ bad v ↔ ¬ accept v (Φ v i.2))
    (hd : ∀ v, (deleted v).card = rem * Fintype.card D)
    (hu : ∀ v i, i ∈ deleted v ↔ unused (Φ v i.2))
    (σ : V → F →+* L) (point : V → X → L)
    (Z : W → Matrix (D × G) (D × G) F)
    (raw : W → Matrix (D × G) (D × G) (MvPolynomial X F))
    (prec H : ℝ),
    let sample := fun v w => ((Q484.Local.waveShear (π v) (raw w)).map
      (MvPolynomial.map (σ v))).map (MvPolynomial.eval (point v))
    let reject := fun v => bad v ∪ deleted v
    let keep := fun v y => accept v y ∧ ¬ unused y
    let masked := fun v w => Matrix.of fun i j =>
      if keep v (π v i).2 then σ v (Z w i j) else 0
    let cut := fun v w => Matrix.of fun i j =>
      if keep v (π v i).2 then sample v w i j else 0
    (∀ v w i, i ∉ bad v → ∀ j, ‖σ v (Z w i j) - sample v w i j‖ ≤ (2:ℝ)^(-40*prec)) →
    (∀ v w i, i ∉ reject v → ∀ j, ‖σ v (Z w i j)‖ ≤ (2:ℝ)^H) →
    ∀ v, (reject v).card ≤ Fintype.card (D × G) / q + rem * Fintype.card D ∧
      (reject v).card * q ≤ Fintype.card (D × G) + rem * Fintype.card D * q ∧
      (∀ i, i ∈ reject v ↔ ¬ keep v (π v i).2) ∧
      (∀ w i, i ∈ reject v → ∀ j, masked v w i j = 0 ∧ cut v w i j = 0) ∧
      (∀ w i j, ‖masked v w i j‖ ≤ (2:ℝ)^H) ∧
      ∀ w i j, ‖masked v w i j - cut v w i j‖ ≤ (2:ℝ)^(-40*prec) := by
  classical
  intro F L G D V W X _ _ _ _ Φ π hπ accept unused bad deleted q rem hq hb hpole hd hu
  intro σ point Z raw prec H sample reject keep masked cut hclose hsize v
  have hc : (reject v).card ≤ Fintype.card (D × G) / q + rem * Fintype.card D :=
    (Finset.card_union_le (bad v) (deleted v)).trans (Nat.add_le_add (hb v) (hd v).le)
  have he : ∀ i, i ∈ reject v ↔ ¬ keep v (π v i).2 := by
    intro i
    simp only [reject, Finset.mem_union, hpole, hu, keep, hπ]
    tauto
  refine ⟨hc, ?_, he, ?_, ?_, ?_⟩
  · refine (Nat.mul_le_mul_right q hc).trans ?_
    rw [Nat.add_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  · intro w i hi j
    have hn := (he i).mp hi
    simp [masked, cut, hn]
  · intro w i j
    by_cases hk : keep v (π v i).2
    · have hi : i ∉ reject v := fun h => (he i).mp h hk
      simpa only [masked, Matrix.of_apply, if_pos hk] using hsize v w i hi j
    · simp only [masked, Matrix.of_apply, if_neg hk, norm_zero]
      positivity
  · intro w i j
    by_cases hk : keep v (π v i).2
    · have hi : i ∉ bad v := fun h => (he i).mp (Finset.mem_union_left _ h) hk
      simpa only [masked, cut, Matrix.of_apply, if_pos hk] using hclose v w i hi j
    · simp only [masked, cut, Matrix.of_apply, if_neg hk, sub_self, norm_zero]
      positivity
