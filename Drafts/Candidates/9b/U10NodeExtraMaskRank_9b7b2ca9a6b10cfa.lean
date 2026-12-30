import Q484.Local.WaveShear

theorem Q484.Mixed.u10NodeExtraMaskRank :
open scoped Classical in
∀ {F G D V W : Type} [Field F] [Fintype G] [Fintype D]
    (π : V → Equiv.Perm (D × G)) (pole unused : G → Prop)
    (accept : V → G → Prop)
    (hsafe : ∀ v y, accept v y → ¬ pole y)
    (bad deleted : V → Finset (D × G))
    (hb : ∀ v i, i ∈ bad v ↔ ¬ accept v (π v i).2)
    (hd : ∀ v i, i ∈ deleted v ↔ unused (π v i).2)
    (N cost : ℕ)
    (hcost : ∀ v, (bad v).card * N^2 ≤ cost * Fintype.card (D × G))
    (raw : W → Matrix (D × G) (D × G) F)
    (corr : Matrix (D × G) (D × G) F),
    let exactGrid := fun (w : W) => Matrix.of fun i j : D × G =>
      if ¬ pole i.2 ∧ ¬ unused i.2 then raw w i j else 0
    let strong := fun (v : V) (w : W) => Matrix.of fun i j : D × G =>
      if accept v (π v i).2 ∧ ¬ unused (π v i).2 then
        Q484.Local.waveShear (π v) (raw w) i j else 0
    ∀ v,
      let extra := (bad v \ deleted v).filter fun i => ¬ pole (π v i).2
      (∀ i, i ∈ extra ↔ ¬ accept v (π v i).2 ∧ ¬ unused (π v i).2 ∧ ¬ pole (π v i).2) ∧
      ∀ (s : Finset W) (x : W → F),
        let diff := (∑ w ∈ s, x w • Q484.Local.waveShear (π v) (exactGrid w * corr)) -
          (∑ w ∈ s, x w • strong v w) * Q484.Local.waveShear (π v) corr
        diff.rank ≤ extra.card ∧ extra.card * N^2 ≤ cost * Fintype.card (D × G) := by
  classical
  intro F G D V W _ _ _ π pole unused accept hsafe bad deleted hb hd N cost hcost raw corr
  intro exactGrid strong v extra
  have hx : ∀ i, i ∈ extra ↔ ¬ accept v (π v i).2 ∧ ¬ unused (π v i).2 ∧ ¬ pole (π v i).2 := by
    intro i
    simp only [extra, Finset.mem_filter, Finset.mem_sdiff, hb, hd, and_assoc]
  refine ⟨hx, ?_⟩
  intro s x diff
  constructor
  · apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro i hi
    have he : ∀ w k, Q484.Local.waveShear (π v) (exactGrid w) i k = strong v w i k := by
      intro w k
      have iffkeep : (¬ pole (π v i).2 ∧ ¬ unused (π v i).2) ↔
          (accept v (π v i).2 ∧ ¬ unused (π v i).2) := by
        constructor
        · intro h
          exact ⟨Classical.byContradiction fun hn => hi ((hx i).mpr ⟨hn, h.2, h.1⟩), h.2⟩
        · exact fun h => ⟨hsafe v _ h.1, h.2⟩
      simp only [exactGrid, strong, Q484.Local.waveShear, Matrix.submatrix_apply,
        Matrix.of_apply, iffkeep]
    funext j
    change diff i j = 0
    dsimp only [diff]
    rw [Matrix.sub_apply, sub_eq_zero, Finset.sum_mul]
    rw [Matrix.sum_apply, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro w _
    rw [← Q484.Local.waveShear_mul, smul_mul_assoc, Matrix.smul_apply, Matrix.smul_apply]
    simp only [Matrix.mul_apply, he]
  · have hs : extra ⊆ bad v := fun i hi => (hb v i).mpr ((hx i).mp hi).1
    exact (Nat.mul_le_mul_right _ (Finset.card_le_card hs)).trans (hcost v)
