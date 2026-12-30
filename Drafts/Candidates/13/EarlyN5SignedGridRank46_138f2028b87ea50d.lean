import EarlyN5FrequencyBijection30
import EarlyN5ShiftBound30
import Q484.Smooth.GlobalShiftBoundary

namespace Q484.Unnumbered20

theorem earlyN5SignedGridRank46
    (loss : ∀ {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {N : ℕ} [NeZero N] (origin : W → I → ℤ)
    (disjoint : Function.Injective (Q484.Corners.boxPosition (N := N) origin))
    (i : I) (u : ℤ) (R : ℝ) (hR : 1 ≤ R)
    (frequency : 4 * |(u : ℝ)| * R^19 ≤ (N : ℝ)),
    let f : I → ℤ := fun j => if j = i then u else 0
    4 * R^19 * ((Q484.Corners.globalMatrix N origin (-f) 1 -
      Q484.Smooth.blockShiftLetter N W f).rank : ℝ) ≤
      (Fintype.card (W × (I → Fin N)) : ℝ))
    {W X : Type} [Fintype W] [DecidableEq W] [Fintype X]
    (N k s n : ℕ) [NeZero N] (R : ℝ) (hR : 1 ≤ R)
    (hn : 2 * (n : ℝ) ≤ R) (hs : s = Nat.log 2 ⌊(N : ℝ) / R^20⌋₊)
    (origin : W → Fin k → ℤ)
    (disjoint : Function.Injective (Q484.Corners.boxPosition (N := N) origin))
    (e : (W × (Fin k → Fin N)) ≃ X) :
    (s = 0 → ¬ ∃ r : ℕ, r < s) ∧
    ∀ r : ℕ, r < s → ∀ z : ℤ, -(n : ℤ) ≤ z → z ≤ n →
      let u := (2 : ℤ)^r * z
      4 * |(u : ℝ)| * R^19 ≤ (N : ℝ) ∧
      ∀ i : Fin k,
        let f : Fin k → ℤ := fun j => if j = i then u else 0
        let delta := Q484.Corners.globalMatrix N origin (-f) 1 -
          Q484.Smooth.blockShiftLetter N W f
        (delta.reindex e e).rank = delta.rank ∧
        4 * R^19 * ((delta.reindex e e).rank : ℝ) ≤ (Fintype.card X : ℝ) := by
  have shift := earlyN5ShiftBound30 N s n R hR hn hs
  refine ⟨shift.1, ?_⟩
  intro r hr z hlo hhi u
  obtain ⟨a, ⟨ha, he⟩, _⟩ := (earlyN5FrequencyBijection30 n).2.1 z hlo hhi
  have freq : 4 * |(u : ℝ)| * R^19 ≤ (N : ℝ) := by
    have hz : (a : ℝ) - n = (z : ℝ) := by exact_mod_cast he
    have h := shift.2 r hr a ha
    rw [hz] at h
    simpa only [u, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using h
  refine ⟨freq, ?_⟩
  intro i f delta
  have eq : (delta.reindex e e).rank = delta.rank := Matrix.rank_reindex e e delta
  refine ⟨eq, ?_⟩
  rw [eq, ← Fintype.card_congr e]
  exact loss origin disjoint i u R hR freq

end Q484.Unnumbered20
