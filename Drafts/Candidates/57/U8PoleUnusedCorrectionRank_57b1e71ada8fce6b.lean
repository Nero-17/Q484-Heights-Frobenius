import U8UnusedGridPoleRows
namespace Q484.Local
open scoped Classical
set_option maxHeartbeats 3000000
theorem u8PoleUnusedCorrectionRank : (open Q484.Local in open scoped Classical in
∀ {F R D W V : Type} [Field F] [Fintype R] [DecidableEq R] [Fintype D] [DecidableEq D]
    {n N : ℕ} [NeZero N]
    (e : Q484.Readout.FullGrid (Fin n) N ≃ R × D)
    (rem : Finset R) (blocks : Finset (Finset R))
    (idx : R ≃ Σ g : ↥blocks ⊕ ↥rem, Fin (greedyWidth rem blocks g))
    (M : W → R → Matrix D D F)
    (C : Matrix (R × D) (R × D) F) (c d poleCost : ℕ)
    (hrem : rem.card * d < Fintype.card R)
    (hc : (1 - C).rank * d ≤ 2 * c * Fintype.card (R × D))
    (pole : V → Finset (Q484.Readout.FullGrid (Fin n) N))
    (hp : ∀ v, (pole v).card * N^2 ≤ poleCost * Fintype.card (R × D))
    (Z : V → W → Matrix (Q484.Readout.FullGrid (Fin n) N) (Q484.Readout.FullGrid (Fin n) N) F),
    let masked := fun u r => Sum.elim (fun _ : ↥blocks => M u r)
      (fun _ : ↥rem => (0 : Matrix D D F)) (idx r).1
    let unused := Finset.univ.image (fun z : ↥rem × D =>
      e.symm (idx.symm ⟨.inr z.1, (0 : Fin 1)⟩, z.2))
    (∀ v u i, i ∉ pole v ∪ unused → ∀ j, Z v u i j = u8RowMatrix (M u) (e i) (e j)) →
    ∀ v, (pole v ∪ unused).card * d * N^2 ≤
      (poleCost * d + N^2) * Fintype.card (R × D) ∧
    ∀ (s : Finset W) (x : W → F),
      ((∑ u ∈ s, x u • Z v u) -
        ∑ u ∈ s, x u • ((u8RowMatrix (masked u) * C).submatrix e e)).rank * d * N^2 ≤
          ((2 * c + 1) * N^2 + poleCost * d) * Fintype.card (R × D)) := by
  intro F R D W V _ _ _ _ _ n N _ e rem blocks idx M C c d poleCost hrem hc pole hp Z masked unused hz v
  obtain ⟨hu, _, _, hkeep⟩ := u8UnusedGridPoleRows e rem blocks idx M
    (fun _ => False) (by intro u i hi; exact hi.elim)
  have hsmall : unused.card * d ≤ Fintype.card (R × D) := by
    change unused.card = rem.card * Fintype.card D at hu
    rw [hu, Fintype.card_prod, Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ hrem.le
  have hrows : (pole v ∪ unused).card * d * N^2 ≤
      (poleCost * d + N^2) * Fintype.card (R × D) := by
    calc
      _ ≤ ((pole v).card + unused.card) * d * N^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Finset.card_union_le _ _))
      _ = (pole v).card * N^2 * d + unused.card * d * N^2 := by ring
      _ ≤ poleCost * Fintype.card (R × D) * d + Fintype.card (R × D) * N^2 :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (hp v)) (Nat.mul_le_mul_right _ hsmall)
      _ = _ := by ring
  refine ⟨hrows, ?_⟩
  intro s x
  let A := ∑ u ∈ s, x u • u8RowMatrix (masked u)
  have loss : ((∑ u ∈ s, x u • Z v u) - A.submatrix e e).rank ≤ (pole v ∪ unused).card := by
    apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro i hi
    have hn : i ∉ unused := fun h => hi (Finset.mem_union.mpr (.inr h))
    funext j
    simp only [Matrix.row, Matrix.sub_apply, Matrix.submatrix_apply, A, Matrix.sum_apply,
      Matrix.smul_apply, Pi.zero_apply]
    apply sub_eq_zero.mpr
    apply Finset.sum_congr rfl
    intro u _
    rw [hz v u i hi j, hkeep u i hn j]
  have heq : (∑ u ∈ s, x u • ((u8RowMatrix (masked u) * C).submatrix e e)) =
      (A * C).submatrix e e := by
    ext i j
    simp only [A, Finset.sum_mul, smul_mul_assoc, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.submatrix_apply]
  rw [heq]
  have expand : (∑ u ∈ s, x u • Z v u) - (A * C).submatrix e e =
      ((∑ u ∈ s, x u • Z v u) - A.submatrix e e) + (A * (1 - C)).submatrix e e := by
    rw [mul_sub, mul_one]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.submatrix_apply]
    abel
  rw [expand]
  have hr : ((A * (1 - C)).submatrix e e).rank ≤ (1 - C).rank := by
    exact (Matrix.rank_submatrix_le _ _ _).trans (Matrix.rank_mul_le_right _ _)
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Q484.Tensor.rankSumBound _ _))).trans ?_
  rw [Nat.add_mul, Nat.add_mul]
  refine (Nat.add_le_add ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ loss)).trans hrows)
    (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right d hr).trans hc))).trans ?_
  exact le_of_eq (by ring)
end Q484.Local
