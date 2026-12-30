import Q484.Smooth.GlobalShiftBoundary

namespace Q484.Smooth

theorem earlyN5FrequencyRankLoss :
    ∀ {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {N : ℕ} [NeZero N] (origin : W → I → ℤ)
    (disjoint : Function.Injective (Q484.Corners.boxPosition (N := N) origin))
    (i : I) (u : ℤ) (R : ℝ) (hR : 1 ≤ R)
    (frequency : 4 * |(u : ℝ)| * R^19 ≤ (N : ℝ)),
    let f : I → ℤ := fun j => if j = i then u else 0
    4 * R^19 * ((Q484.Corners.globalMatrix N origin (-f) 1 -
      Q484.Smooth.blockShiftLetter N W f).rank : ℝ) ≤
      (Fintype.card (W × (I → Fin N)) : ℝ) := by
  intro W I _ _ _ _ N _ origin disjoint i u R hR frequency f
  have hsum : (∑ j, (f j).natAbs) = u.natAbs := by
    rw [Finset.sum_eq_single i]
    · simp [f]
    · intro j _ hji
      simp [f, hji]
    · simp
  have hr := globalShiftBoundary_scaled origin disjoint f
  rw [hsum] at hr
  have hc := Nat.cast_le (α := ℝ) |>.mpr hr
  rw [Nat.cast_mul, Nat.cast_mul] at hc
  have hu : (u.natAbs : ℝ) = |(u : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [hu] at hc
  have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hp : 0 ≤ 4 * R^19 := by positivity
  apply le_of_mul_le_mul_right _ hn
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hc hp).trans ?_
  calc
    _ = (Fintype.card (W × (I → Fin N)) : ℝ) * (4 * |(u : ℝ)| * R^19) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left frequency (by positivity)

end Q484.Smooth
