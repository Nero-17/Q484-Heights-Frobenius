import Q484.Local.GridBlocks
import Q484.Local.GreedySize
namespace Q484.Local
open scoped Classical
set_option maxHeartbeats 4000000
theorem n9ZeroRightShearBound : open Q484.Local in
open scoped Classical in
∀ {F L R D : Type} [Field F] [NormedField L] [Fintype R] [Fintype D]
    (rem : Finset R) (blocks : Finset (Finset R))
    (idx : R ≃ Σ g : ↥blocks ⊕ ↥rem, Fin (greedyWidth rem blocks g)),
    let t := greedyWidth rem blocks
    ∀ (P P' : ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) F)
      (hl : ∀ b : ↥blocks, P' (.inl b) = P (.inl b))
      (hr : ∀ r : ↥rem, P' (.inr r) = 0)
      (π : Equiv.Perm (D × R)) (σ : F →+* L) (B : ℝ) (hB : 0 ≤ B),
      let U := sumGrid (gridBlockIndex idx D) P
      let U' := sumGrid (gridBlockIndex idx D) P'
      let old := (U.submatrix (fun i => (π i).swap) (fun i => (π i).swap)).map σ
      let new := (U'.submatrix (fun i => (π i).swap) (fun i => (π i).swap)).map σ
      let unused := fun i => ∃ r : ↥rem, (idx (π i).2).1 = Sum.inr r
      (∀ i j, new i j = if unused i then 0 else old i j) ∧
      ((∀ i j, ‖σ (U i j)‖ ≤ B) → (∀ i j, ‖σ (U' i j)‖ ≤ B) ∧
        (∀ i j, ‖new i j‖ ≤ B)) ∧
      ∀ A : Matrix (D × R) (D × R) L, (∀ i k, unused k → A i k = 0) →
        A * new = A * old := by
  classical
  intro F L R D _ _ _ _ rem blocks idx t P P' hl hr π σ B hB
  intro U U' old new unused
  let E := gridBlockIndex idx D
  let drop := fun a : R × D => ∃ r : ↥rem, (idx a.1).1 = Sum.inr r
  have entry (a z : R × D) : U' a z = if drop a then 0 else U a z := by
    change sumGrid E P' a z = if drop a then 0 else sumGrid E P a z
    obtain ⟨⟨g,y⟩,rfl⟩ := E.symm.surjective a
    obtain ⟨⟨g',y'⟩,rfl⟩ := E.symm.surjective z
    by_cases he : g = g'
    · subst g'
      rw [sumGrid_diag,sumGrid_diag]
      have tag : (idx (E.symm ⟨g,y⟩).1).1 = g := by
        change (idx (idx.symm ⟨g,y.1⟩)).1 = g
        rw [idx.apply_symm_apply]
      unfold drop
      rw [tag]
      cases g with
      | inl b => simp [hl]
      | inr r => simp [hr]
    · rw [sumGrid_offdiag E P' he,sumGrid_offdiag E P he]
      simp
  have mapped (i j : D × R) : new i j = if unused i then 0 else old i j := by
    change σ (U' (π i).swap (π j).swap) =
      if unused i then 0 else σ (U (π i).swap (π j).swap)
    rw [entry]
    change σ (if unused i then 0 else U (π i).swap (π j).swap) = _
    split <;> simp
  refine ⟨mapped,?_,?_⟩
  · intro h
    have hu (i j : R × D) : ‖σ (U' i j)‖ ≤ B := by
      rw [entry]
      split
      · simpa using hB
      · exact h i j
    exact ⟨hu,fun i j => hu (π i).swap (π j).swap⟩
  · intro A ha
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [mapped]
    by_cases hk : unused k
    · rw [ha i k hk,zero_mul,zero_mul]
    · rw [if_neg hk]
end Q484.Local
