import Mathlib

namespace Q484.AddChange

theorem atlasN7PadicRho (p : ℕ) [hp : Fact p.Prime] (L : Type*)
    [NormedField L] [NormedAlgebra ℚ_[p] L] :
    ‖(p : L)‖ < 1 ∧ 0 < ‖(p : L)‖ ∧ ‖(p : L)‖ ≤ 1 ∧
      ‖(p : L)‖ ^ (p - 1) ≤ ‖(p : L)‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] L) p, norm_algebraMap']
  have h : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  refine ⟨h, norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero), h.le, ?_⟩
  have he : 1 ≤ p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg (p : ℚ_[p])) h.le he

#print axioms atlasN7PadicRho
end Q484.AddChange
