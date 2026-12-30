import Mathlib

namespace Q484.N6

private theorem floor_error (x d : ℝ) (hd : 0 < d) :
    |x - (⌊x * d⌋ : ℝ) / d| ≤ 1 / d := by
  have h := Int.floor_le (x * d)
  have h' := Int.lt_floor_add_one (x * d)
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hd).mpr h)), sub_le_iff_le_add, ← add_div, le_div_iff₀ hd]
  linarith

theorem dyadic_family (ι : Type) (z : ι → ℂ) (b : ℕ) :
    ∃ p q : ι → ℤ, Real.log ((2 : ℝ) ^ b) = (b : ℝ) * Real.log 2 ∧
      ∀ i, p i = ⌊(z i).re * (2 : ℝ) ^ b⌋ ∧ q i = ⌊(z i).im * (2 : ℝ) ^ b⌋ ∧
        ‖z i - Complex.mk ((p i : ℝ) / 2 ^ b) ((q i : ℝ) / 2 ^ b)‖ ≤
          2 * (2 : ℝ)⁻¹ ^ b := by
  refine ⟨fun i => ⌊(z i).re * (2 : ℝ) ^ b⌋, fun i => ⌊(z i).im * (2 : ℝ) ^ b⌋,
    Real.log_pow _ _, ?_⟩
  intro i
  refine ⟨rfl, rfl, ?_⟩
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hd : 0 < (2 : ℝ) ^ b := by positivity
  refine (add_le_add (floor_error (z i).re _ hd) (floor_error (z i).im _ hd)).trans ?_
  rw [one_div, inv_pow, two_mul]

end Q484.N6
