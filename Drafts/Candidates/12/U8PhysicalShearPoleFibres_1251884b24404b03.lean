import Q484.Criterion.DiscMasks
import Q484.Readout.ShiftConjugate
import Q484.Main.GridDiscard
namespace Q484.Criterion
open Q484.Local Q484.Main Q484.Readout
open scoped Classical
set_option maxHeartbeats 3000000 in
theorem u8PhysicalShearPoleFibres : (open Q484.Local Q484.Main Q484.Readout Q484.Criterion in open scoped Classical in
∀ {V D : Type} [Fintype D] {n N l : ℕ} [NeZero N]
    (S : Finset (Fin l → ℕ))
    (idx : D × FullGrid (Fin n) N ≃ FullGrid (Fin n) N × ↥S)
    (hidx : ∀ k i, (idx (k,i)).1 = i)
    (b : V → Fin n → ZMod N)
    (bad : V → Fin N → Finset (Fin n → ZMod N))
    (c : ℕ)
    (h : ∀ v a, (bad v a).card * N^2 ≤ 2*c * Nat.card (Fin n → ZMod N)),
    let G := FullGrid (Fin n) N
    let accept := fun (v : V) (y : G) =>
      let x := (discShear (b v)).symm y
      ∀ j, gridLabel x j ∉ bad v x.1
    ∀ v : V,
    let E := (shiftPerm S idx (discShear (b v))).trans idx
    let poles := (Finset.univ : Finset (D × G)).filter fun i => ¬ accept v (E i).1
    let rows := (Finset.univ : Finset G).filter fun y => ∃ j, gridLabel y j ∈ bad v y.1
    poles = (Finset.univ : Finset D).product rows ∧
    poles.card = Fintype.card D * rows.card ∧
    poles.card * N^2 ≤ (n+1)*(2*c) * Fintype.card (G × ↥S)) := by
  intro V D _ n N l _ S idx hidx b bad c h G accept v E poles rows
  have eq : poles = (Finset.univ : Finset D).product rows := by
    ext ⟨k,y⟩
    have fst : (E (k,y)).1 = discShear (b v) y := by
      simp [E, shiftPerm, hidx]
    simp only [poles, Finset.mem_filter, Finset.mem_univ, true_and, fst,
      Finset.mem_product, rows]
    simp [accept]
  have card : poles.card = Fintype.card D * rows.card := by
    rw [eq]
    exact (Finset.card_product (Finset.univ : Finset D) rows).trans (by rw [Finset.card_univ])
  refine ⟨eq, card, ?_⟩
  obtain ⟨cover, hc, keep⟩ := grid_discard (bad v) (2*c) (h v)
  have sub : rows ⊆ cover := by
    intro y hy
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hy).2
    by_contra hn
    exact keep y hn j hj
  have bound := (Nat.mul_le_mul_right (N^2) (Finset.card_le_card sub)).trans hc
  rw [Nat.card_eq_fintype_card] at bound
  rw [card, ← Fintype.card_congr idx, Fintype.card_prod, Nat.mul_assoc]
  exact (Nat.mul_le_mul_left (Fintype.card D) bound).trans
    (le_of_eq (Nat.mul_left_comm _ _ _))
end Q484.Criterion
