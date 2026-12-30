import Q484.Local.GroupRankNormalized
import Q484.Local.GreedyIndex

namespace Q484.Local
open NumberField
open scoped NumberField Classical

theorem u8BlockMaskRank :
open NumberField Q484.Local in
open scoped NumberField Classical in
∀ {F R D W : Type} [Field F] [NumberField F] [AddCommGroup R] [Fintype R]
    [DecidableEq R] [Fintype D] [DecidableEq D]
    (rem : Finset R) (blocks : Finset (Finset R))
    (idx : R ≃ Σ g : ↥blocks ⊕ ↥rem, Fin (Q484.Local.greedyWidth rem blocks g))
    (M : W → R → Matrix D D F),
    let N := fun u r => Sum.elim (fun _ : ↥blocks => M u r) (fun _ : ↥rem => (0 : Matrix D D F)) (idx r).1
    let A := fun P : R → Matrix D D F => Matrix.of fun i j : R × D => if i.1 = j.1 then P j.1 i.2 j.2 else 0
    ∀ (s : Finset W) (x : W → F),
      ((∑ u ∈ s, x u • A (M u)) - ∑ u ∈ s, x u • A (N u)).rank ≤ rem.card * Fintype.card D := by
  intro F R D W _ _ _ _ _ _ _ rem blocks idx M N A s x
  classical
  let right : ↥rem × D → R × D := fun z =>
    (idx.symm ⟨.inr z.1, (0 : Fin 1)⟩, z.2)
  let rows := Finset.univ.image right
  have hcard : rows.card ≤ rem.card * Fintype.card D := by
    unfold rows
    exact Finset.card_image_le.trans (by simp [Fintype.card_prod])
  refine le_trans (Matrix.rank_le_card_of_support_subset _ rows ?_) hcard
  rw [Function.support_subset_iff']
  intro i hi
  have kept (u : W) : N u i.1 = M u i.1 := by
    obtain ⟨⟨g,k⟩, h⟩ := (show ∃ z, idx i.1 = z from ⟨_,rfl⟩)
    cases g with
    | inl b => simp [N,h]
    | inr r =>
      exfalso
      apply hi
      refine Finset.mem_image.mpr ⟨(r,i.2), Finset.mem_univ _, ?_⟩
      have hk : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      apply Prod.ext
      · change idx.symm ⟨.inr r, (0 : Fin 1)⟩ = i.1
        apply idx.injective
        rw [idx.apply_symm_apply, h, hk]
      · rfl
  funext j
  simp only [Matrix.row, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Pi.zero_apply]
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro u _
  by_cases hij : i.1 = j.1
  · simp [A, ← hij, kept u]
  · simp [A, hij]

end Q484.Local
