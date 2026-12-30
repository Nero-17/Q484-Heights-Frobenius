import EarlyN5SignedGridRank46
import Q484.Corners.Lift
import Q484.Smooth.GlobalShiftBoundary

namespace Q484.Unnumbered20

theorem earlyN5SignedGridLift47
    (loss : ∀ {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {N : ℕ} [NeZero N] (origin : W → I → ℤ)
    (disjoint : Function.Injective (Q484.Corners.boxPosition (N := N) origin))
    (i : I) (u : ℤ) (R : ℝ) (hR : 1 ≤ R)
    (frequency : 4 * |(u : ℝ)| * R^19 ≤ (N : ℝ)),
    let f : I → ℤ := fun j => if j = i then u else 0
    4 * R^19 * ((Q484.Corners.globalMatrix N origin (-f) 1 -
      Q484.Smooth.blockShiftLetter N W f).rank : ℝ) ≤
      (Fintype.card (W × (I → Fin N)) : ℝ))
    {T Y W X : Type} [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
    [Fintype W] [DecidableEq W] [Fintype X]
    (N k s n : ℕ) [NeZero N] (R : ℝ) (hR : 1 ≤ R)
    (hn : 2 * (n : ℝ) ≤ R) (hs : s = Nat.log 2 ⌊(N : ℝ) / R^20⌋₊)
    (origin : W → Fin k → ℤ)
    (disjoint : Function.Injective (Q484.Corners.boxPosition (N := N) origin))
    (e : (T × Y × W × (Fin k → Fin N)) ≃ X) :
    (s = 0 → ¬ ∃ r : ℕ, r < s) ∧
    ∀ r : ℕ, r < s → ∀ z : ℤ, -(n : ℤ) ≤ z → z ≤ n →
      let u := (2 : ℤ)^r * z
      4 * |(u : ℝ)| * R^19 ≤ (N : ℝ) ∧
      ∀ i : Fin k,
        let f : Fin k → ℤ := fun j => if j = i then u else 0
        let A := Q484.Corners.globalMatrix N origin (-f) 1
        let B := Q484.Smooth.blockShiftLetter N W f
        let delta := Q484.Compression.registerShift T (Q484.Compression.registerShift Y A) -
          Q484.Compression.registerShift T (Q484.Compression.registerShift Y B)
        (delta.reindex e e).rank = delta.rank ∧
        4 * R^19 * ((delta.reindex e e).rank : ℝ) ≤ (Fintype.card X : ℝ) := by
  have base := earlyN5SignedGridRank46 loss N k s n R hR hn hs origin disjoint (Equiv.refl _)
  refine ⟨base.1, ?_⟩
  intro r hr z hlo hhi u
  have mode := base.2 r hr z hlo hhi
  refine ⟨mode.1, ?_⟩
  intro i f A B delta
  have eq : (delta.reindex e e).rank = delta.rank := Matrix.rank_reindex e e delta
  refine ⟨eq, ?_⟩
  have inner : 4 * R^19 * ((A - B).rank : ℝ) ≤ (Fintype.card (W × (Fin k → Fin N)) : ℝ) := by
    have h := (mode.2 i).2
    rw [(mode.2 i).1] at h
    exact h
  have hl : delta.rank ≤ Fintype.card T * (Fintype.card Y * (A - B).rank) :=
    (Q484.Corners.registerShift_rank_sub T (Q484.Compression.registerShift Y A)
      (Q484.Compression.registerShift Y B)).trans
      (Nat.mul_le_mul_left _ (Q484.Corners.registerShift_rank_sub Y A B))
  rw [eq, ← Fintype.card_congr e]
  have cards : Fintype.card (T × Y × W × (Fin k → Fin N)) =
      Fintype.card T * (Fintype.card Y * Fintype.card (W × (Fin k → Fin N))) := by
    simp only [Fintype.card_prod]
  rw [cards]
  have hc := (Nat.cast_le (α := ℝ)).mpr hl
  simp only [Nat.cast_mul] at hc ⊢
  have hp : 0 ≤ 4 * R^19 := by positivity
  refine (mul_le_mul_of_nonneg_left hc hp).trans ?_
  calc
    _ = (Fintype.card T : ℝ) * ((Fintype.card Y : ℝ) * (4 * R^19 * ((A - B).rank : ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left inner (by positivity)) (by positivity)

end Q484.Unnumbered20
