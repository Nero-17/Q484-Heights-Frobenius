import Q484.Criterion.DiscMasks
import Q484.Readout.ShiftConjugate
import Q484.Smooth.GlobalShiftLetter
import Q484.Local.GreedyIndex
namespace Q484.Criterion
open Q484.Local Q484.Main Q484.Readout Q484.Smooth Q484.Arch
open scoped Classical Fin.CommRing
set_option maxHeartbeats 3000000 in
theorem u8PhysicalRetainedPoleFibres : (open Q484.Local Q484.Main Q484.Readout Q484.Smooth Q484.Arch in open scoped Classical Fin.CommRing in
∀ {n N l : ℕ} [NeZero N] (J : ℕ)
    (rem : Finset (FullGrid (Fin n) N)) (blocks : Finset (Finset (FullGrid (Fin n) N)))
    (idx : FullGrid (Fin n) N ≃ Σ g : ↥blocks ⊕ ↥rem, Fin (greedyWidth rem blocks g))
    (b : Fin n → ZMod N) (bad : Fin N → Finset (Fin n → ZMod N)),
    let G := FullGrid (Fin n) N
    let Φ := discShear b
    let e := globalJetOrder G l J
    let E := (shiftPerm (jetIndices l J) e Φ).trans e
    let unused := fun r => ∃ t : ↥rem, (idx r).1 = Sum.inr t
    let keep := fun y : G => ∀ j, gridLabel (Φ.symm y) j ∉ bad (Φ.symm y).1
    let miss := Finset.univ.filter (fun y => ¬ unused (Φ y) ∧ ¬ keep (Φ y))
    let rows := (Finset.univ : Finset G).filter fun y => ∃ j, gridLabel y j ∈ bad y.1
    let poles := (Finset.univ : Finset (JetIndex l J × G)).filter fun i => ¬ keep (E i).1
    let deleted := Finset.univ.image (fun z : JetIndex l J × ↥rem =>
      (z.1, Φ.symm (idx.symm ⟨.inr z.2, (0 : Fin 1)⟩)))
    miss ⊆ rows ∧
    (Finset.univ : Finset (JetIndex l J)).product miss = poles \ deleted ∧
    miss.card * Fintype.card (JetIndex l J) ≤ poles.card) := by
  intro n N l _ J rem blocks idx b bad G Φ e E unused keep miss rows poles deleted
  have tag (r : G) : unused r ↔ ∃ z : ↥rem,
      idx.symm ⟨.inr z, (0 : Fin 1)⟩ = r := by
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z, ?_⟩
      apply idx.injective
      rw [idx.apply_symm_apply]
      generalize idx r = a at hz ⊢
      obtain ⟨g,i⟩ := a
      change g = Sum.inr z at hz
      subst g
      have hi : (0 : Fin 1) = i := Subsingleton.elim _ _
      cases hi
      rfl
    · rintro ⟨z, rfl⟩
      exact ⟨z, by rw [idx.apply_symm_apply]⟩
  have del (k : JetIndex l J) (y : G) : (k,y) ∈ deleted ↔ unused (Φ y) := by
    rw [tag]
    constructor
    · intro h
      obtain ⟨⟨a,z⟩,_,hz⟩ := Finset.mem_image.mp h
      refine ⟨z, ?_⟩
      exact Φ.symm_apply_eq.mp (congrArg Prod.snd hz)
    · rintro ⟨z,hz⟩
      exact Finset.mem_image.mpr ⟨(k,z), Finset.mem_univ _, Prod.ext rfl (Φ.symm_apply_eq.mpr hz)⟩
  have sub : miss ⊆ rows := by
    intro y hy
    have hn := (Finset.mem_filter.mp hy).2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [keep] using hn⟩
  have heq : (Finset.univ : Finset (JetIndex l J)).product miss = poles \ deleted := by
    ext ⟨k,y⟩
    have first : (E (k,y)).1 = Φ y := by
      simp [E, shiftPerm, e, globalJetOrder]
    rw [Finset.mem_sdiff, del]
    change (k,y) ∈ ((Finset.univ : Finset (JetIndex l J)) ×ˢ miss) ↔ _
    simp only [Finset.mem_product, Finset.mem_univ, true_and, miss, poles,
      Finset.mem_filter, first]
    exact and_comm
  refine ⟨sub, heq, ?_⟩
  have bound : (poles \ deleted).card ≤ poles.card := Finset.card_le_card Finset.sdiff_subset
  rw [← heq] at bound
  rw [Nat.mul_comm, ← Finset.card_univ (α := JetIndex l J), ← Finset.card_product]
  exact bound
end Q484.Criterion
