import Q484.Local.GridBlocks
import Q484.Local.GreedySize
import Q484.Local.PartitionRank
namespace Q484.Local
open scoped Classical
set_option maxHeartbeats 4500000
theorem u8SelectedZeroRightCorrection : (open Q484.Local in
open scoped Classical in
∀ {F I J A R D W : Type} [Field F] [Fintype I] [Nonempty I] [Fintype J] [Fintype A]
    [Fintype R] [DecidableEq R] [Fintype D] [DecidableEq D]
    (g c d : ℕ) (hg : 0 < g) (hcg : Fintype.card J * g ≤ c)
    (hp : 3 * (Fintype.card I * Fintype.card I) < Fintype.card (J → A))
    (S : Finset R) (hd : d ^ 2 ≤ S.card)
    (rem : Finset R) (blocks : Finset (Finset R))
    (idx : R ≃ Σ r : ↥blocks ⊕ ↥rem, Fin (greedyWidth rem blocks r))
    (hr : rem.card * d < Fintype.card R)
    (hl : ∀ B : ↥blocks, S.card ≤ B.val.card * d)
    (M : W → R → Matrix D D F),
    let t := greedyWidth rem blocks
    ∀ (P : ∀ r, Matrix (Fin (t r) × D) (Fin (t r) × D) F)
      (loss : ∀ r, (1 - P r).rank ≤ c * Fintype.card D),
    let N := fun u r => Sum.elim (fun _ : ↥blocks => M u r) (fun _ : ↥rem => (0 : Matrix D D F)) (idx r).1
    let row := fun B : R → Matrix D D F => Matrix.of fun i j : R × D =>
      if i.1 = j.1 then B j.1 i.2 j.2 else 0
    let C := sumGrid (gridBlockIndex idx D) P
    1 ≤ c ∧ ∃ P' : ∀ r, Matrix (Fin (t r) × D) (Fin (t r) × D) F,
      let C' := sumGrid (gridBlockIndex idx D) P'
      (∀ r : ↥blocks, P' (.inl r) = P (.inl r)) ∧
      (∀ r : ↥rem, P' (.inr r) = 0) ∧
      (∀ r, (1 - P' r).rank ≤ c * Fintype.card D) ∧
      (1 - C').rank * d ≤ 2 * c * Fintype.card (R × D) ∧
      (∀ u, row (M u) * C' = row (N u) * C) ∧
      (∀ u, row (N u) * C' = row (N u) * C) ∧
      ∀ (s : Finset W) (x : W → F),
        ((∑ u ∈ s, x u • row (M u)) - ∑ u ∈ s, x u • (row (N u) * C)).rank * d ≤
          2 * c * Fintype.card (R × D)) := by
  classical
  intro F I J A R D W _ _ _ _ _ _ _ _ _ g c d hg hcg hp S hd rem blocks idx hr hl M
  intro t P loss N row C
  have hj : 0 < Fintype.card J := by
    by_contra! h
    rw [Fintype.card_fun, Nat.eq_zero_of_le_zero h, pow_zero] at hp
    have hi := Nat.mul_pos (Fintype.card_pos (α := I)) (Fintype.card_pos (α := I))
    omega
  have hc : 1 ≤ c := (Nat.mul_pos hj hg).trans_le hcg
  let P' : ∀ r, Matrix (Fin (t r) × D) (Fin (t r) × D) F :=
    fun r => match r with
    | .inl b => P (.inl b)
    | .inr _ => 0
  have hP : ∀ r, (1 - P' r).rank ≤ c * Fintype.card D := by
    rintro (b|b)
    · exact loss (.inl b)
    · refine (1 - P' (.inr b)).rank_le_card_width.trans ?_
      rw [Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ hc
  refine ⟨hc,P',?_⟩
  intro C'
  let e := gridBlockIndex idx D
  have fac (b : ↥blocks ⊕ ↥rem) :
      ∃ (L : Matrix (Fin (t b) × D) (Fin (1 - P' b).rank) F)
        (V : Matrix (Fin (1 - P' b).rank) (Fin (t b) × D) F), L * V = 1 - P' b := by
    let T := (1 - P' b).toLin'
    let a := (Module.finBasis F (LinearMap.range T)).equivFun
    let L := (LinearMap.range T).subtype.comp a.symm.toLinearMap
    let V := a.toLinearMap.comp T.rangeRestrict
    have he : L.comp V = T := by
      ext x k
      simp [L,V]
    have hm := congrArg LinearMap.toMatrix' he
    rw [LinearMap.toMatrix'_comp] at hm
    change L.toMatrix' * V.toMatrix' = (1 - P' b).toLin'.toMatrix' at hm
    rw [LinearMap.toMatrix'_toLin'] at hm
    exact ⟨_,_,hm⟩
  choose L V hLV using fac
  have he : 1 - sumGrid e P' =
      permutedBlockLoss (H := fun b => Fin (1 - P' b).rank) e e L V := by
    ext i j
    obtain ⟨⟨a,x⟩,rfl⟩ := e.symm.surjective i
    obtain ⟨⟨b,y⟩,rfl⟩ := e.symm.surjective j
    rw [Matrix.sub_apply]
    by_cases h : a = b
    · subst b
      rw [sumGrid_diag]
      unfold permutedBlockLoss
      rw [Matrix.of_apply,e.apply_symm_apply,e.apply_symm_apply]
      simp [hLV,Matrix.one_apply,Matrix.sub_apply]
    · rw [sumGrid_offdiag e _ h]
      have hne : e.symm ⟨a,x⟩ ≠ e.symm ⟨b,y⟩ :=
        fun eq => h (congrArg Sigma.fst (e.symm.injective eq))
      simp [permutedBlockLoss,Matrix.one_apply,hne,Ne.symm h]
  have rank : (1 - C').rank * d ≤ 2 * c * Fintype.card (R × D) := by
    apply greedy_raw_rank rem blocks idx S.card d hd hr hl c D (Equiv.refl _)
    change (1 - sumGrid e P').rank ≤ _
    rw [he]
    refine (permutedBlockLoss_rank (H := fun b => Fin (1 - P' b).rank) e e L V).trans ?_
    exact Finset.sum_le_sum fun b _ => (Fintype.card_fin _).le.trans (hP b)
  have prod (u : W) : row (M u) * C' = row (N u) * C ∧ row (N u) * C' = row (N u) * C := by
    let block := fun (B : R → Matrix D D F) (g : ↥blocks ⊕ ↥rem) =>
      Matrix.of fun i j : Fin (t g) × D =>
        if i.1 = j.1 then B (idx.symm ⟨g,j.1⟩) i.2 j.2 else 0
    have repr (B : R → Matrix D D F) : row B = sumGrid e (block B) :=
      gridPointBlocks idx (fun r i j => B r i j)
    have left (b : ↥blocks) : block (N u) (.inl b) = block (M u) (.inl b) := by
      ext i j : 2
      simp [block,N]
    have right (b : ↥rem) : block (N u) (.inr b) = 0 := by
      ext i j : 2
      simp [block,N]
    change row (M u) * sumGrid e P' = row (N u) * sumGrid e P ∧
      row (N u) * sumGrid e P' = row (N u) * sumGrid e P
    rw [repr (M u),repr (N u),sumGrid_mul,sumGrid_mul,sumGrid_mul]
    constructor <;> apply congrArg (sumGrid e) <;> funext b
    · cases b with
      | inl a => rw [left a]; rfl
      | inr a => rw [right a]; simp [P']
    · cases b with
      | inl a => rfl
      | inr a => rw [right a]; simp
  refine ⟨fun _ => rfl,fun _ => rfl,hP,rank,fun u => (prod u).1,fun u => (prod u).2,?_⟩
  intro s x
  have hmul : (∑ u ∈ s, x u • row (M u)) * (1 - C') =
      (∑ u ∈ s, x u • row (M u)) - ∑ u ∈ s, x u • (row (N u) * C) := by
    rw [mul_sub,mul_one,Finset.sum_mul]
    simp only [Matrix.smul_mul,fun u => (prod u).1]
  rw [← hmul]
  exact (Nat.mul_le_mul_right d (Matrix.rank_mul_le_right _ _)).trans rank
end Q484.Local
