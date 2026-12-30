import U8FixedCorrectionOffsetHeight
namespace Q484.Local
open scoped Classical
set_option maxHeartbeats 2000000
theorem u8UnusedGridPoleRows : (open Q484.Local in open scoped Classical in
∀ {F R D W : Type} [Field F] [Fintype R] [DecidableEq R] [Fintype D] [DecidableEq D]
    {n N : ℕ} [NeZero N]
    (e : Q484.Readout.FullGrid (Fin n) N ≃ R × D)
    (rem : Finset R) (blocks : Finset (Finset R))
    (idx : R ≃ Σ g : ↥blocks ⊕ ↥rem, Fin (greedyWidth rem blocks g))
    (M : W → R → Matrix D D F)
    (pole : Q484.Readout.FullGrid (Fin n) N → Prop)
    (hpole : ∀ u i, pole i → ∀ l, M u (e i).1 (e i).2 l = 0),
    let masked := fun u r => Sum.elim (fun _ : ↥blocks => M u r)
      (fun _ : ↥rem => (0 : Matrix D D F)) (idx r).1
    let unused := Finset.univ.image (fun z : ↥rem × D =>
      e.symm (idx.symm ⟨.inr z.1, (0 : Fin 1)⟩, z.2))
    unused.card = rem.card * Fintype.card D ∧
      (∀ i, i ∈ unused ↔ ∃ r : ↥rem, (idx (e i).1).1 = Sum.inr r) ∧
      (∀ u i, pole i ∨ i ∈ unused → ∀ j, u8RowMatrix (masked u) (e i) (e j) = 0) ∧
      ∀ u i, i ∉ unused → ∀ j, u8RowMatrix (masked u) (e i) (e j) =
        u8RowMatrix (M u) (e i) (e j)) := by
  intro F R D W _ _ _ _ _ n N _ e rem blocks idx M pole hpole
  intro masked unused
  have tag (i : Q484.Readout.FullGrid (Fin n) N) :
      i ∈ unused ↔ ∃ r : ↥rem, (idx (e i).1).1 = Sum.inr r := by
    constructor
    · intro hi
      obtain ⟨⟨r, l⟩, _, rfl⟩ := Finset.mem_image.mp hi
      exact ⟨r, by simp⟩
    · rintro ⟨r, hr⟩
      have singleton : ∀ x : Σ g : ↥blocks ⊕ ↥rem, Fin (greedyWidth rem blocks g),
          x.1 = Sum.inr r → x = ⟨.inr r, (0 : Fin 1)⟩ := by
        rintro ⟨g, k⟩ hg
        change g = Sum.inr r at hg
        subst g
        have hk : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        rw [hk]
      refine Finset.mem_image.mpr ⟨(r, (e i).2), Finset.mem_univ _, ?_⟩
      apply e.injective
      rw [Equiv.apply_symm_apply]
      apply Prod.ext
      · apply idx.injective
        exact (idx.apply_symm_apply _).trans (singleton _ hr).symm
      · rfl
  refine ⟨?_, tag, ?_, ?_⟩
  · dsimp only [unused]
    rw [Finset.card_image_of_injective]
    · simp [Fintype.card_prod]
    · intro x y h
      have hpair := e.symm.injective h
      have hidx := idx.symm.injective (congrArg Prod.fst hpair)
      exact Prod.ext (Sum.inr.inj (congrArg Sigma.fst hidx)) (congrArg (fun z : R × D => z.2) hpair)
  · intro u i h j
    simp only [u8RowMatrix, Matrix.of_apply]
    split
    next he =>
      rw [← he]
      dsimp only [masked]
      cases htag : (idx (e i).1).1 with
      | inl b =>
        rcases h with h | h
        · exact hpole u i h _
        · obtain ⟨r, hr⟩ := (tag i).mp h
          rw [htag] at hr
          contradiction
      | inr r => rfl
    next => rfl
  · intro u i h j
    simp only [u8RowMatrix, Matrix.of_apply]
    split
    next he =>
      rw [← he]
      dsimp only [masked]
      cases htag : (idx (e i).1).1 with
      | inl b => rfl
      | inr r => exact (h ((tag i).mpr ⟨r, htag⟩)).elim
    next => rfl
end Q484.Local
