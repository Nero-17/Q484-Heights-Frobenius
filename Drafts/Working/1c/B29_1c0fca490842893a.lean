import Mathlib
namespace Q484.JAppEarly

theorem bench18_B29 {N : ℕ} [NeZero N]
    (S : AddSubgroup (Fin 3 → Fin 3 → ZMod N)) (proper : S ≠ ⊤)
    (diagonal : ∀ i : Fin 3, Pi.single i (Pi.single i (1 : ZMod N)) ∈ S)
    (symmetric : ∀ i j : Fin 3,
      Pi.single i (Pi.single j (1 : ZMod N)) +
      Pi.single j (Pi.single i (1 : ZMod N)) ∈ S) :
    ∃ c : Fin 3 → Fin 3 → ZMod N, (∀ i, c i i = 0) ∧
      (∀ i j, c j i = -c i j) ∧ (∃ i j, c i j ≠ 0) ∧
      ∀ x ∈ S, (∑ i, ∑ j, c i j * x i j) = 0 := by
  classical
  let χ : (Fin 3 → Fin 3 → ZMod N) → AddChar S ℂ := fun c =>
    { toFun := fun x => ZMod.stdAddChar (∑ i, ∑ j, c i j * x.val i j)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := by
        intro x y
        simp only [AddSubgroup.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib,
          AddChar.map_add_eq_mul] }
  have hlt : Fintype.card (AddChar S ℂ) < Fintype.card (Fin 3 → Fin 3 → ZMod N) := by
    rw [AddChar.card_eq]
    apply Fintype.card_lt_of_injective_not_surjective (fun x : S => x.val) Subtype.val_injective
    intro hsur
    apply proper
    apply top_unique
    intro x _
    obtain ⟨y, rfl⟩ := hsur x
    exact y.property
  have hn : ¬Function.Injective χ := fun hi =>
    (not_le_of_gt hlt) (Fintype.card_le_of_injective χ hi)
  unfold Function.Injective at hn
  push_neg at hn
  obtain ⟨u,v,huv,hne⟩ := hn
  let c := u - v
  have vanish : ∀ x ∈ S, (∑ i, ∑ j, c i j * x i j) = 0 := by
    intro x hx
    have he := congrArg (fun ψ : AddChar S ℂ => ψ ⟨x,hx⟩) huv
    change ZMod.stdAddChar (∑ i, ∑ j, u i j * x i j) =
      ZMod.stdAddChar (∑ i, ∑ j, v i j * x i j) at he
    simp only [c, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (ZMod.injective_stdAddChar he)
  have unit_eval (i j : Fin 3) :
      (∑ k, ∑ l, c k l * (Pi.single i (Pi.single j (1 : ZMod N)) : Fin 3 → Fin 3 → ZMod N) k l) = c i j := by
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, Finset.sum_eq_single j]
      · rw [Pi.single_eq_same, mul_one]
      · intro l _ hl
        rw [Pi.single_eq_of_ne hl, mul_zero]
      · simp
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk]
      simp
    · simp
  refine ⟨c, ?_, ?_, ?_, vanish⟩
  · intro i
    exact (unit_eval i i).symm.trans (vanish _ (diagonal i))
  · intro i j
    have hh := vanish _ (symmetric i j)
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib] at hh
    rw [unit_eval i j, unit_eval j i] at hh
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hh)
  · by_contra! hz
    apply hne
    funext i j
    exact sub_eq_zero.mp (hz i j)
end Q484.JAppEarly
