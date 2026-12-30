import Q484.Compression.BoxLayer
import Q484.Corners.PhysicalCoupling

namespace Q484.Compression
open Q484.Smooth
open scoped Classical

theorem earlyN5TerminalRows52 {σ Z : Type} [Fintype σ] [DecidableEq σ] [Fintype Z]
    (full : Finset σ) (m J T k L d : ℕ) (hd : 0 < (fullᶜ).card)
    (dim : (fullᶜ).card ≤ k * L * d)
    (A B : Matrix (RetainedBox full m J × Z) (RetainedBox full m J × Z) ℂ)
    (inner : ∀ i j : RetainedBox full m J × Z, blockDegree fullᶜ i.1.val.val + T < J → A i j = B i j) :
    ∃ bad : Finset (RetainedBox full m J × Z),
      J * bad.card ≤ k * L * d * T * Fintype.card (RetainedBox full m J × Z) ∧
      Function.support (A - B).row ⊆ bad := by
  classical
  let bad := Finset.univ.filter (fun i : RetainedBox full m J × Z =>
    J ≤ blockDegree fullᶜ i.1.val.val + T)
  refine ⟨bad, ?_, ?_⟩
  · let e := retainedBoxEquiv full m J
    let S := jetIndices (fullᶜ).card J \ jetIndices (fullᶜ).card (J-T)
    have mem (i : ↥bad) : (e i.val.1).2.val ∈ S := by
      have hi := (Finset.mem_filter.mp i.property).2
      rw [Finset.mem_sdiff, mem_jetIndices, mem_jetIndices]
      change jetDegree (e i.val.1).2.val < J ∧ ¬ jetDegree (e i.val.1).2.val < J-T
      rw [show jetDegree (e i.val.1).2.val = blockDegree fullᶜ i.val.1.val.val from
        retainedBoxEquiv_degree full m J i.val.1]
      exact ⟨i.val.1.property, not_lt.mpr (Nat.sub_le_iff_le_add.mpr hi)⟩
    let f : ↥bad → ((↥full → Fin m) × ↥S) × Z :=
      fun i => (((e i.val.1).1, ⟨(e i.val.1).2.val, mem i⟩), i.val.2)
    have inj : Function.Injective f := by
      intro i j h
      have a := congrArg Prod.fst h
      have left := congrArg Prod.fst a
      have right := congrArg Prod.snd a
      have coord := congrArg (fun z : ↥S => z.val) right
      have passive := congrArg Prod.snd h
      exact Subtype.ext (Prod.ext (e.injective (Prod.ext left (Subtype.ext coord))) passive)
    have hc := Fintype.card_le_of_injective f inj
    rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe] at hc
    refine (Nat.mul_le_mul_left J hc).trans ?_
    rw [Fintype.card_prod, Fintype.card_congr e, Fintype.card_prod, ← jetIndices_card_eq]
    have h := (jet_terminal_ratio (fullᶜ).card J T hd).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right T dim))
    calc
      _ = (Fintype.card (↥full → Fin m) * (J * S.card)) * Fintype.card Z := by ac_rfl
      _ ≤ (Fintype.card (↥full → Fin m) * (k * L * d * T *
          (jetIndices (fullᶜ).card J).card)) * Fintype.card Z :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
      _ = _ := by ac_rfl
  · intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra h
    apply hi
    funext j
    change A i j - B i j = 0
    exact sub_eq_zero.mpr (inner i j (lt_of_not_ge h))

end Q484.Compression
