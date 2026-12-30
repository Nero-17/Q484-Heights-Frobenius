import Mathlib

namespace Q484.Unnumbered20

theorem earlyN5GridDepth45 (x : ℝ) (b : ℕ) :
    (x < 0 → ⌊x⌋₊ = 0 ∧ Nat.log 2 ⌊x⌋₊ = 0) ∧
    (0 ≤ x → ⌊Real.logb 2 x⌋₊ = Nat.log 2 ⌊x⌋₊) ∧
    (Nat.log 2 ⌊x⌋₊ = 0 ↔ x < 2) ∧
    (Nonempty (Fin (b * Nat.log 2 ⌊x⌋₊) × Bool) ↔ 0 < b ∧ 2 ≤ x) := by
  have hpos : 0 < Nat.log 2 ⌊x⌋₊ ↔ 2 ≤ x := by
    rw [Nat.log_pos_iff, Nat.le_floor_iff' (by decide : (2 : ℕ) ≠ 0)]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hx
    have h := Nat.floor_eq_zero.mpr (hx.trans zero_lt_one)
    exact ⟨h, by rw [h, Nat.log_zero_right]⟩
  · intro hx
    by_cases h : 1 ≤ x
    · have e := Real.floor_logb_natCast (b := 2) hx
      rw [Int.log_of_one_le_right 2 h] at e
      simpa only [Nat.cast_ofNat, Int.floor_toNat, Int.toNat_natCast] using congrArg Int.toNat e
    · have hlt := lt_of_not_ge h
      have hn := Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) hx hlt.le
      rw [Nat.floor_eq_zero.mpr (hn.trans_lt zero_lt_one),
        Nat.floor_eq_zero.mpr hlt, Nat.log_zero_right]
  · exact (Nat.eq_zero_iff_not_pos).trans ((not_congr hpos).trans not_le)
  · constructor
    · rintro ⟨⟨i, _⟩⟩
      have hp : 0 < b * Nat.log 2 ⌊x⌋₊ := (Nat.zero_le i.val).trans_lt i.isLt
      constructor
      · by_contra h
        simp [show b = 0 by omega] at hp
      · apply hpos.mp
        by_contra h
        simp [show Nat.log 2 ⌊x⌋₊ = 0 by omega] at hp
    · rintro ⟨hb, hx⟩
      exact ⟨(⟨0, Nat.mul_pos hb (hpos.mpr hx)⟩, false)⟩

end Q484.Unnumbered20
