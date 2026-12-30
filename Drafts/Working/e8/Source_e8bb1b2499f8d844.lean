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
  let L : (Fin 3 → Fin 3 → ZMod N) → (Fin 3 → Fin 3 → ZMod N) →+ ZMod N := fun c =>
    { toFun := fun x => ∑ i, ∑ j, c i j * x i j
      map_zero' := by simp
      map_add' := by intro x y; simp [mul_add, Finset.sum_add_distrib] }
  let F : (Fin 3 → Fin 3 → ZMod N) → AddChar S ℂ := fun c => ZMod.stdAddChar.compAddMonoidHom ((L c).comp S.subtype)
  have hn : ¬ Function.Injective F := by
    intro hi
    have hle := Fintype.card_le_of_injective F hi
    rw [AddChar.card_eq] at hle
    have hs : ¬ Function.Surjective S.subtype := by
      intro h
      apply proper
      apply top_unique
      intro x _
      obtain ⟨y, rfl⟩ := h x
      exact y.property
    have hinj : Function.Injective S.subtype := Subtype.val_injective
    exact hs ((Fintype.bijective_iff_injective_and_card S.subtype).mpr ⟨hinj, le_antisymm (Fintype.card_le_of_injective _ hinj) hle⟩).2
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨a, b, hab, hne⟩ := hn
  let c := a - b
  have hz : ∀ x ∈ S, (∑ i, ∑ j, c i j * x i j) = 0 := by
    intro x hx
    have he := congrArg (fun χ : AddChar S ℂ => χ ⟨x, hx⟩) hab
    change ZMod.stdAddChar (L a x) = ZMod.stdAddChar (L b x) at he
    have heq := ZMod.injective_stdAddChar he
    simpa [c, L, sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr heq
  refine ⟨c, ?_, ?_, ?_, hz⟩
  · intro i
    simpa [Pi.single_apply, ite_apply, mul_ite] using hz _ (diagonal i)
  · intro i j
    apply eq_neg_of_add_eq_zero_left
    simpa [Pi.single_apply, ite_apply, mul_add, mul_ite, Finset.sum_add_distrib] using hz _ (symmetric j i)
  · by_contra! h
    apply hne
    funext i j
    exact sub_eq_zero.mp (h i j)
end Q484.JAppEarly
