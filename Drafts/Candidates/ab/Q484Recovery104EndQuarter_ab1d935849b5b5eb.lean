import Q484.Smooth.Relative

namespace Q484.Compression

theorem recovery104EndQuarter {X : Type} [Fintype X]
    (s m U bits q : ℕ) (M R : ℝ) (hM : 1 ≤ M)
    (hbits : q + (U^400+U+2) ≤ bits)
    (hsize : (Fintype.card X : ℝ)^2 *
      ((Fintype.card X : ℝ)^(m*s) * M^(m*s)) * (4*R+4) ≤ (2 : ℝ)^q) :
    let cap := (Fintype.card X : ℝ)^(m*s) * M^(m*s)
    let e := 2 / (2 : ℝ)^bits
    (Fintype.card X : ℝ) * ((Fintype.card X : ℝ) * (e * cap) * (R + e)) +
      (Fintype.card X : ℝ) * ((Fintype.card X : ℝ) * (R * cap) * e) ≤
        1 / (2 : ℝ)^(U^400+U+2) := by
  intro cap e
  have hm : 0 ≤ M := zero_le_one.trans hM
  have hc : 0 ≤ cap := by unfold cap; positivity
  have he : e ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have hpow := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hbits
  rw [pow_add] at hpow
  calc
    _ = ((Fintype.card X : ℝ)^2 * cap * (4*R + 2*e)) / (2 : ℝ)^bits := by
      unfold e
      ring
    _ ≤ (2 : ℝ)^q / (2 : ℝ)^bits := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (mul_le_mul_of_nonneg_left (show 4*R + 2*e ≤ 4*R+4 by linarith)
        (show 0 ≤ (Fintype.card X : ℝ)^2 * cap by positivity)).trans hsize
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact hpow

end Q484.Compression
