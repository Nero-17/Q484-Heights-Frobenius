import U8UnusedGridPoleRows
import Q484.Smooth.GlobalShiftLetter
import Q484.Readout.ShiftConjugate
import Q484.Local.GridTaylor
namespace Q484.Local
open scoped Classical Fin.CommRing
open Q484.Arch Q484.Smooth Q484.Readout
set_option maxHeartbeats 4000000 in
theorem n9PhysicalUnusedShearRank : (open Q484.Arch Q484.Local Q484.Smooth Q484.Readout in
open scoped Classical Fin.CommRing in
∀ {F W : Type} [Field F] {n N l : ℕ} [NeZero N] (J : ℕ)
    (Φ : Equiv.Perm (FullGrid (Fin n) N))
    (rem : Finset (FullGrid (Fin n) N)) (blocks : Finset (Finset (FullGrid (Fin n) N)))
    (idx : FullGrid (Fin n) N ≃ Σ g : ↥blocks ⊕ ↥rem, Fin (greedyWidth rem blocks g))
    (a : W → FullGrid (Fin n) N → (Fin l → ℕ) → F),
    let jets := jetIndices l J
    let e := globalJetOrder (FullGrid (Fin n) N) l J
    let π := shiftPerm jets e Φ
    let unused := fun r => ∃ t : ↥rem, (idx r).1 = Sum.inr t
    let deleted := Finset.univ.image (fun z : JetIndex l J × ↥rem =>
      (z.1, Φ.symm (idx.symm ⟨.inr z.2, (0 : Fin 1)⟩)))
    let raw := fun w => waveShear π (shiftedJet jets e 1 (a w))
    let masked := fun w => waveShear π (shiftedJet jets e 1
      (fun r j => if unused r then 0 else a w r j))
    deleted.card = rem.card * Fintype.card (JetIndex l J) ∧
    (∀ i, i ∈ deleted ↔ unused (Φ i.2)) ∧
    (∀ w i j, masked w i j = if unused (Φ i.2) then 0 else raw w i j) ∧
    ∀ (s : Finset W) (x : W → F)
      (corr : Matrix (JetIndex l J × FullGrid (Fin n) N) (JetIndex l J × FullGrid (Fin n) N) F),
      (((∑ w ∈ s, x w • raw w) - ∑ w ∈ s, x w • masked w) * waveShear π corr).rank ≤
        rem.card * Fintype.card (JetIndex l J)) := by
  classical
  intro F W _ n N l _ J Φ rem blocks idx a jets e π unused deleted raw masked
  have tag (i : JetIndex l J × FullGrid (Fin n) N) : i ∈ deleted ↔ unused (Φ i.2) := by
    constructor
    · intro hi
      obtain ⟨⟨j,r⟩,_,rfl⟩ := Finset.mem_image.mp hi
      exact ⟨r, by simp⟩
    · rintro ⟨r,hr⟩
      have single : ∀ z : Σ g : ↥blocks ⊕ ↥rem, Fin (greedyWidth rem blocks g),
          z.1 = Sum.inr r → z = ⟨.inr r, (0 : Fin 1)⟩ := by
        rintro ⟨g,k⟩ hg
        change g = Sum.inr r at hg
        subst g
        rw [Subsingleton.elim (α := Fin 1) k 0]
      refine Finset.mem_image.mpr ⟨(i.1,r), Finset.mem_univ _, Prod.ext rfl ?_⟩
      change Φ.symm (idx.symm ⟨.inr r, (0 : Fin 1)⟩) = i.2
      rw [← single (idx (Φ i.2)) hr, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have card : deleted.card = rem.card * Fintype.card (JetIndex l J) := by
    unfold deleted
    rw [Finset.card_image_of_injective]
    · simp [Fintype.card_prod, Nat.mul_comm]
    · rintro ⟨j,r⟩ ⟨k,s⟩ h
      have hh := idx.symm.injective (Φ.symm.injective (congrArg Prod.snd h))
      have hj := congrArg Prod.fst h
      exact Prod.ext hj (Sum.inr.inj (congrArg Sigma.fst hh))
  have rows (w : W) (i j : JetIndex l J × FullGrid (Fin n) N) :
      masked w i j = if unused (Φ i.2) then 0 else raw w i j := by
    have pi (k : JetIndex l J × FullGrid (Fin n) N) : (e (π k)).1 = Φ k.2 := by
      simp [π, shiftPerm, e, globalJetOrder]
    by_cases h : Φ i.2 = Φ j.2
    · simp [masked, raw, waveShear, shiftedJet, pi, h]
      <;> split_ifs <;> rfl
    · simp [masked, raw, waveShear, shiftedJet, pi, h]
  refine ⟨card, tag, rows, ?_⟩
  intro s x corr
  rw [← card]
  apply Matrix.rank_le_card_of_support_subset _ deleted
  rw [Function.support_subset_iff']
  intro i hi
  have hu := mt (tag i).mpr hi
  funext j
  simp [Matrix.mul_apply, Matrix.sum_apply, rows, hu]
end Q484.Local
