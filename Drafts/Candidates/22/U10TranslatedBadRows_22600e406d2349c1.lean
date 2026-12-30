import Q484.Main.GridDiscard
import Q484.Local.DiscReceivingRows

open Q484.Readout Q484.Main Q484.Local Finset
open scoped Classical Fin.CommRing
namespace Q484.Mixed

theorem u10TranslatedBadRows {n N : ℕ} [NeZero N]
    {I J : Type} [Fintype J] [DecidableEq I] [DecidableEq J]
    (b : Fin n → ZMod N) (bad : Fin N → Finset (Fin n → ZMod N))
    (c : ℕ) (bound : ∀ a, (bad a).card * N^2 ≤ c * Nat.card (Fin n → ZMod N))
    (S : Finset I) (shift : I → FullGrid (Fin n) N) :
    ∃ rows : Finset (FullGrid (Fin n) N),
      rows.card * N^2 ≤ S.card * ((n+1)*c * Nat.card (FullGrid (Fin n) N)) ∧
      (univ (α := J) ×ˢ rows).card * N^2 ≤
        Fintype.card J * (S.card * ((n+1)*c * Nat.card (FullGrid (Fin n) N))) ∧
      ∀ y ∉ rows, ∀ i ∈ S, ∀ j,
        gridLabel ((discShear b).symm (y + shift i)) j ∉
          bad ((discShear b).symm (y + shift i)).1 := by
  obtain ⟨D,hD,good⟩ := grid_discard bad c bound
  let move := fun i => (Equiv.addRight (shift i)).trans (discShear b).symm
  let rows := S.biUnion (fun i => D.map (move i).symm.toEmbedding)
  have hrows : rows.card * N^2 ≤ S.card * ((n+1)*c * Nat.card (FullGrid (Fin n) N)) := by
    calc
      _ ≤ (∑ i ∈ S, (D.map (move i).symm.toEmbedding).card) * N^2 :=
        Nat.mul_le_mul_right _ (Finset.card_biUnion_le)
      _ = S.card * (D.card * N^2) := by simp [Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ hD
  refine ⟨rows,hrows,?_,?_⟩
  · rw [card_product, card_univ, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hrows
  · intro y hy i hi
    apply good (move i y)
    intro hm
    exact hy (mem_biUnion.mpr ⟨i,hi,mem_map.mpr ⟨move i y,hm,(move i).symm_apply_apply y⟩⟩)

end Q484.Mixed
