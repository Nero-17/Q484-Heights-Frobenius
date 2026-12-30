import Mathlib

namespace Q484.Main

theorem atlasN7CrossLower {K ι : Type*} [NormedField K] [IsUltrametricDist K]
    (X Z : ι → K) (i j : ι) {c : ℝ} (hc : 0 < c)
    (hXi : c ≤ ‖X i‖) (hZj : ‖Z j‖ = 1) (hXj : ‖X j‖ ≤ 1)
    (hcross : ‖X i * Z j - X j * Z i‖ < c) : c ≤ ‖Z i‖ := by
  by_contra! hZi
  have hsmall : ‖X j * Z i‖ < c := by
    rw [norm_mul]
    rcases lt_or_eq_of_le hXj with hlt | heq
    · exact (mul_le_mul_of_nonneg_left hZi.le (norm_nonneg _)).trans_lt
        (by simpa using mul_lt_mul_of_pos_right hlt hc)
    · rwa [heq, one_mul]
  have h := IsUltrametricDist.norm_add_le_max (X i * Z j - X j * Z i) (X j * Z i)
  rw [sub_add_cancel, norm_mul (X i), hZj, mul_one] at h
  exact (not_lt_of_ge hXi) (h.trans_lt (max_lt hcross hsmall))

end Q484.Main
