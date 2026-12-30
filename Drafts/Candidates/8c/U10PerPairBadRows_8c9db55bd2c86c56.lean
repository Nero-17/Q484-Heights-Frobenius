import Q484.Main.GridDiscard
import Q484.Local.DiscReceivingRows

open Q484.Readout Q484.Main Q484.Local Finset
open scoped Classical Fin.CommRing
namespace Q484.Mixed

theorem u10PerPairBadRows {n N : ℕ} [NeZero N]
    {V W J : Type} [Fintype J] [DecidableEq J]
    (b : V → Fin n → ZMod N)
    (bad : V → Fin N → Finset (Fin n → ZMod N))
    (c : ℕ) (bound : ∀ v a, (bad v a).card * N^2 ≤ (2*c) * Nat.card (Fin n → ZMod N))
    (shift : V → W → FullGrid (Fin n) N) :
    ∃ rows : V → W → Finset (FullGrid (Fin n) N),
      let deleted := (Fintype.card J * ((n+1)*(2*c) * Nat.card (FullGrid (Fin n) N))) / N^2
      (∀ v w, (univ (α := J) ×ˢ rows v w).card ≤ deleted) ∧
      (∀ v w, Fintype.card J * (rows v w).card ≤ deleted) ∧
      ∀ v w y, y ∉ rows v w → ∀ j,
        gridLabel ((discShear (b v)).symm (y + shift v w)) j ∉
          bad v ((discShear (b v)).symm (y + shift v w)).1 := by
  choose D hD good using fun v => grid_discard (bad v) (2*c) (bound v)
  let move := fun v w => (Equiv.addRight (shift v w)).trans (discShear (b v)).symm
  let rows := fun v w => (D v).map (move v w).symm.toEmbedding
  refine ⟨rows, ?_⟩
  intro deleted
  have cap : ∀ v w, Fintype.card J * (rows v w).card ≤ deleted := by
    intro v w
    apply (Nat.le_div_iff_mul_le (pow_pos (NeZero.pos N) 2)).mpr
    rw [Nat.mul_assoc]
    simpa only [rows, Finset.card_map] using Nat.mul_le_mul_left (Fintype.card J) (hD v)
  refine ⟨?_, cap, ?_⟩
  · intro v w
    rw [card_product, card_univ]
    exact cap v w
  · intro v w y hy
    apply good v (move v w y)
    intro hm
    exact hy (mem_map.mpr ⟨move v w y,hm,(move v w).symm_apply_apply y⟩)

end Q484.Mixed
