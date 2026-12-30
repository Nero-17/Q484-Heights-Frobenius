import Q484.Criterion.DiscBadCount
import Q484.Local.GreedyIndex
import Q484.ReceivingFull.RaiseSelection
namespace Q484.Local
open Q484.Local Q484.Readout Q484.Division Q484.ReceivingFull
open scoped Classical Fin.CommRing
theorem u8GreedySliceJointLoss :
  ∀ {n N : ℕ} [NeZero N] (X : ℝ) (hX : 2 ≤ X) (c : ℕ)
    (S : Finset (FullGrid (Fin n) N))
    (hs : S.card = ⌈X^31⌉₊^2)
    (hsmall : S.card ^ receivingCount n c ≤ N),
    let G := FullGrid (Fin n) N
    let width := ⌊X^31⌋₊
    let t := ⌊X⌋₊^29
    width^2 ≤ S.card ∧ 2*t ≤ width ∧ width ≤ N ∧
    ∀ (rem : Finset G) (blocks : Finset (Finset G))
      (idx : G ≃ Σ g : ↥blocks ⊕ ↥rem, Fin (greedyWidth rem blocks g)),
      rem.card * width < Fintype.card G →
      ∀ (Φ : Equiv.Perm G) (keep : G → Prop) [DecidablePred keep],
        (∀ y, (Finset.univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
          ¬ keep (y + gridTorsionEmbed (Fin n) N a)).card * N ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N)) →
        let unused := fun r => ∃ z : ↥rem, (idx r).1 = Sum.inr z
        let miss := Finset.univ.filter (fun y => ¬ unused (Φ y) ∧ ¬ keep (Φ y))
        (rem.card + miss.card) * t ≤ Fintype.card G := by
  intro n N inst X hX c S hs hsmall
  let G := FullGrid (Fin n) N
  let width := ⌊X^31⌋₊
  let t := ⌊X⌋₊^29
  have hx : 0 ≤ X := by linarith
  have hsq : width^2 ≤ S.card := by
    rw [hs]
    exact Nat.pow_le_pow_left (Nat.floor_le_ceil _) 2
  have htwo : 2 ≤ ⌊X⌋₊ := (Nat.le_floor (by simpa using hX : ((2 : ℕ) : ℝ) ≤ X))
  have hw : 2*t ≤ width := by
    have hpow : ⌊X⌋₊^31 ≤ width := by
      apply Nat.le_floor
      push_cast
      exact pow_le_pow_left₀ (by positivity) (Nat.floor_le hx) _
    calc
      2*t ≤ ⌊X⌋₊^2 * t := Nat.mul_le_mul_right _ (htwo.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))
      _ = ⌊X⌋₊^31 := (pow_add ⌊X⌋₊ 2 29).symm
      _ ≤ width := hpow
  have hn : width ≤ N :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) width).trans
      (hsq.trans ((Nat.le_self_pow (by unfold receivingCount; omega : receivingCount n c ≠ 0) _).trans hsmall))
  refine ⟨hsq, hw, hn, ?_⟩
  intro rem blocks idx hr Φ keep dec hbad
  let unused := fun r => ∃ z : ↥rem, (idx r).1 = Sum.inr z
  let miss := Finset.univ.filter (fun y => ¬ unused (Φ y) ∧ ¬ keep (Φ y))
  have hsub : miss ⊆ Finset.univ.filter (fun y => ¬ keep (Φ y)) := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.2⟩
  have hm := (Nat.mul_le_mul_right N (Finset.card_le_card hsub)).trans
    (Q484.Criterion.discBadCount keep hbad Φ)
  have h₁ := (Nat.mul_le_mul_left rem.card hw).trans hr.le
  have h₂ := (Nat.mul_le_mul_left miss.card (hw.trans hn)).trans hm
  change (rem.card + miss.card) * t ≤ Fintype.card (FullGrid (Fin n) N)
  rw [show rem.card * (2*t) = 2*(rem.card*t) by ring] at h₁
  rw [show miss.card * (2*t) = 2*(miss.card*t) by ring] at h₂
  rw [Nat.add_mul]
  omega
end Q484.Local
