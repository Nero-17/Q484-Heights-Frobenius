import Q484.Compression.BoxLayer

namespace Q484.Compression
open Q484.Smooth
open scoped Classical

theorem earlyN5JetAxes55 {σ Z : Type} [Fintype σ] [DecidableEq σ] [Fintype Z]
    (full : Finset σ) (m J : ℕ)
    (first : RetainedBox full m J × Z → Prop) :
    ∃ e : (RetainedBox full m J × Z) ≃
        (((↥full → Fin m) × Z) × ↥(jetIndices (fullᶜ).card J)),
      (∀ i, (e i).1 = ((retainedBoxEquiv full m J i.1).1, i.2)) ∧
      (∀ i, (e i).2.val = (retainedBoxEquiv full m J i.1).2.val) ∧
      (∀ T i, ((e i).2.val ∈ jetIndices (fullᶜ).card (J-T) ↔
        blockDegree fullᶜ i.1.val.val < J-T) ∧ (first (e.symm (e i)) ↔ first i)) ∧
      (∀ A : Matrix (RetainedBox full m J × Z) (RetainedBox full m J × Z) ℂ,
        (A.reindex e e).rank = A.rank ∧ ∀ i j, A.reindex e e (e i) (e j) = A i j) ∧
      Fintype.card (RetainedBox full m J × Z) =
        Fintype.card ((↥full → Fin m) × Z) * (jetIndices (fullᶜ).card J).card := by
  let jets : JetIndex (fullᶜ).card J ≃ ↥(jetIndices (fullᶜ).card J) :=
    { toFun := fun a => ⟨a.val, (mem_jetIndices _ _ a.val).mpr a.property⟩
      invFun := fun a => ⟨a.val, (mem_jetIndices _ _ a.val).mp a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let c := retainedBoxEquiv full m J
  let e : (RetainedBox full m J × Z) ≃
      (((↥full → Fin m) × Z) × ↥(jetIndices (fullᶜ).card J)) :=
    { toFun := fun i => (((c i.1).1, i.2), jets (c i.1).2)
      invFun := fun z => (c.symm (z.1.1, jets.symm z.2), z.1.2)
      left_inv := by
        rintro ⟨i, z⟩
        simp
      right_inv := by
        rintro ⟨⟨a, z⟩, j⟩
        simp }
  refine ⟨e, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · intro T i
    constructor
    · rw [mem_jetIndices]
      change jetDegree (retainedBoxEquiv full m J i.1).2.val < J-T ↔ _
      rw [retainedBoxEquiv_degree]
    · rw [e.symm_apply_apply]
  · intro A
    refine ⟨Matrix.rank_reindex e e A, ?_⟩
    intro i j
    change A (e.symm (e i)) (e.symm (e j)) = A i j
    rw [e.symm_apply_apply, e.symm_apply_apply]
  · exact (Fintype.card_congr e).trans
      ((Fintype.card_prod _ _).trans (congrArg (Fintype.card ((↥full → Fin m) × Z) * ·)
        (Fintype.card_coe _)))

end Q484.Compression
