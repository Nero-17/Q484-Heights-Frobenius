import Q484.Smooth.GlobalShiftActive
import Q484.Corners.SubboxParameters

namespace Q484.Smooth
open Filter Q484.Scales Q484.Corners

theorem earlyN5ActiveMove103 {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 2 ≤ k) {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let side := ⌊(m i:ℝ)*(D i:ℝ)^(2*a)*R^C⌋₊
      0 < side ∧ side ≤ (m i)^k ∧ (side:ℝ) ≤ (m i:ℝ)*(D i:ℝ)^(2*a)*R^C ∧
      ∀ {slots : ℕ} (ι : Fin k ↪ Fin slots) (z : Fin k → ℤ),
        (∀ j, (z j).natAbs ≤ m i) →
        2 * ⌈R⌉₊^3 * (5 * ∑ j, (activeShift ι z j).natAbs) ≤ side := by
  filter_upwards [subbox_parameters h hk ha C 1 0,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop (k : ℝ)),
    h.D_top.eventually (eventually_ge_atTop 1)] with i hp hkR hD
  intro R side
  obtain ⟨hs,hn,hside,hmove⟩ := hp
  refine ⟨hs,hn,hside,?_⟩
  intro slots ι z hz
  rw [activeShift_sum]
  have hk' : (k : ℝ) ≤ R ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact hkR
  apply hmove z hk'
  intro j
  rw [Real.rpow_zero, mul_one]
  have hd : (1 : ℝ) ≤ D i := by exact_mod_cast hD
  exact (Nat.cast_le.mpr (hz j)).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hd ha.le))

end Q484.Smooth
