import Q484.Scales.TensorScale
import Q484.Smooth.Scales

namespace Q484.Scales
open Filter Asymptotics
set_option maxHeartbeats 2000000

theorem recovery104GridPrecision {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop, 1024 ≤ auxU k (m i) ∧ 0 ≤ gridY (m i) ∧
      1 ≤ gridY (m i)^3 ∧ 2 * gridY (m i)^3 ≤ 2^auxU k (m i) ∧
      1 ≤ gridZ (m i) ∧ 32 * gridZ (m i) ≤ gridY (m i) ∧
      (auxU k (m i):ℝ)^1203 ≤ gridY (m i)^3 ∧
      gridY (m i)^3 = smoothR (m i) ∧
      ((↑(2 * auxU k (m i) : ℕ) : ℝ)^1203 ≤ gridY (m i)^3) ∧
      1024 ≤ gridY (m i) ∧
      2*((↑(2 * auxU k (m i) : ℕ) : ℝ)^400 + 2*↑(2 * auxU k (m i) : ℕ) + 2) ≤
        gridY (m i) := by
  have he := (h.U_R k ((2406:ℕ):ℝ) (show (0:ℝ) < 1 by norm_num)).def
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [h.grid_scales hk, he] with i hgrid he'
  obtain ⟨hu, hy, hcube, hw, hz, hsep, horig⟩ := hgrid
  have hp := smoothR_pos (m i)
  simp only [Real.rpow_natCast, Real.rpow_one, one_mul, Real.norm_eq_abs,
    abs_of_nonneg hp.le, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) (auxU k (m i))) 2406)] at he'
  have hdouble : (↑(2 * auxU k (m i) : ℕ) : ℝ)^1203 ≤ gridY (m i)^3 := by
    rw [gridY_cube]
    have htwo : (2 : ℝ) ≤ auxU k (m i) := by
      exact_mod_cast (show 2 ≤ auxU k (m i) by omega)
    calc
      _ ≤ ((auxU k (m i) : ℝ)^2)^1203 := by
        apply pow_le_pow_left₀ (by positivity)
        rw [Nat.cast_mul, Nat.cast_ofNat, sq]
        exact mul_le_mul_of_nonneg_right htwo (by positivity)
      _ = (auxU k (m i) : ℝ)^2406 := by rw [← pow_mul]
      _ ≤ _ := he'
  exact ⟨hu, hy, hcube, hw, hz, hsep, horig, gridY_cube _, hdouble,
    Q484.Smooth.tail_scale (U := 2 * auxU k (m i)) (by omega) hy hdouble⟩

end Q484.Scales
