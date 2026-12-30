import Mathlib

namespace Q484.FT14PlaceCost

theorem marked : ∀ (N j : ℕ) (a y : ℝ), 0 < N → j ≤ N → 0 < y →
    y ^ N = a ^ j → max 0 (Real.log (max y y⁻¹)) ≤ |Real.log a| := by
  intro N j a y hN hj hy h
  have he := congrArg Real.log h
  rw [Real.log_pow, Real.log_pow] at he
  have hb : |Real.log y| ≤ |Real.log a| := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < N by exact_mod_cast hN)
    calc
      (N : ℝ) * |Real.log y| = |(N : ℝ) * Real.log y| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      _ = (j : ℝ) * |Real.log a| := by
        rw [he, abs_mul, abs_of_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      _ ≤ (N : ℝ) * |Real.log a| :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (abs_nonneg _)
  refine max_le (abs_nonneg _) ?_
  rcases le_total y y⁻¹ with hle | hle
  · rw [max_eq_right hle, Real.log_inv]
    exact (neg_le_abs _).trans hb
  · rw [max_eq_left hle]
    exact (le_abs_self _).trans hb

theorem pure : ∀ (N : ℕ) (y : ℝ), 0 < N → 0 < y → y ^ N = 1 →
    max 0 (Real.log (max y y⁻¹)) = 0 := by
  intro N y hN hy h
  have hb := marked N 0 1 y hN (Nat.zero_le N) hy (by simpa using h)
  apply le_antisymm
  · simpa only [Real.log_one, abs_zero] using hb
  · exact le_max_left _ _

theorem simultaneous : ∀ {W I : Type} (s : Finset W) (rows : Finset I)
    (hr : rows.Nonempty) (N : ℕ) (j : I → ℕ) (a weight : W → ℝ)
    (y : W → I → ℝ), 0 < N → (∀ i ∈ rows, j i ≤ N) →
    (∀ w ∈ s, 0 ≤ weight w) →
    (∀ w i, i ∈ rows → 0 < y w i) →
    (∀ w i, i ∈ rows → y w i ^ N = a w ^ j i) →
    (∀ w, rows.sup' hr (fun i => max 0 (Real.log (max (y w i) (y w i)⁻¹))) ≤
      |Real.log (a w)|) ∧
    (∀ w, a w = 1 → rows.sup' hr
      (fun i => max 0 (Real.log (max (y w i) (y w i)⁻¹))) = 0) ∧
    (∑ w ∈ s, weight w * rows.sup' hr
      (fun i => max 0 (Real.log (max (y w i) (y w i)⁻¹)))) ≤
      ∑ w ∈ s, weight w * |Real.log (a w)| := by
  intro W I s rows hr N j a weight y hN hj hw hy he
  have bound (w : W) : rows.sup' hr
      (fun i => max 0 (Real.log (max (y w i) (y w i)⁻¹))) ≤ |Real.log (a w)| := by
    apply Finset.sup'_le
    intro i hi
    exact marked N (j i) (a w) (y w i) hN (hj i hi) (hy w i hi) (he w i hi)
  refine ⟨bound, ?_, Finset.sum_le_sum fun w h => mul_le_mul_of_nonneg_left (bound w) (hw w h)⟩
  intro w ha
  obtain ⟨i, hi⟩ := hr
  apply le_antisymm
  · simpa [ha] using bound w
  · exact (le_max_left (0 : ℝ) _).trans (Finset.le_sup'
      (fun k => max 0 (Real.log (max (y w k) (y w k)⁻¹))) hi)

end Q484.FT14PlaceCost
