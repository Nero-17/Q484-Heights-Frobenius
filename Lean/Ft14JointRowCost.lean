import Mathlib

namespace Q484.Tower
open Real
open scoped Classical

theorem ft14JointRowCost : ∀ {W I T : Type} [Fintype T] (s : Finset W) (rows : Finset I) (hr : rows.Nonempty)
    (weight : W → ℝ) (a : W → T → ℝ) (y : W → I → T → ℝ)
    (B : T → ℝ) (hw : ∀ w ∈ s, 0 ≤ weight w)
    (hc : ∀ w ∈ s, ∀ i ∈ rows, ∀ t, max 0 (Real.log (max (y w i t) (y w i t)⁻¹)) ≤ |Real.log (a w t)|)
    (hb : ∀ t, (∑ w ∈ s, weight w * |Real.log (a w t)|) ≤ B t),
    (∑ w ∈ s, weight w * rows.sup' hr (fun i => ∑ t, max 0 (Real.log (max (y w i t) (y w i t)⁻¹)))) ≤ ∑ t, B t := by
  intro W I T inst s rows hr weight a y B hw hc hb
  calc
    _ ≤ ∑ w ∈ s, weight w * (∑ t, |Real.log (a w t)|) := by
      apply Finset.sum_le_sum
      intro w hws
      apply mul_le_mul_of_nonneg_left _ (hw w hws)
      apply Finset.sup'_le
      intro i hi
      exact Finset.sum_le_sum fun t _ => hc w hws i hi t
    _ = ∑ t, ∑ w ∈ s, weight w * |Real.log (a w t)| := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ t, B t := Finset.sum_le_sum fun t _ => hb t

end Q484.Tower
