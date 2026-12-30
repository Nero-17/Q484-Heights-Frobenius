import Mathlib
namespace Q484.Height

theorem bench17_B13 {K : Type*} [NormedField K]
    (ultra : ∀ a b : K, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (q σ d : K → K) (t : K) (ht : t ≠ 0)
    (hq : ‖q t - t‖ < ‖t‖)
    (hs : ‖σ (q t) - q t‖ < ‖q t‖)
    (hd : ∃ u : K, ‖u‖ = 1 ∧ d t = t * u) :
    ‖d t‖ = ‖t‖ ∧ ‖q t‖ = ‖t‖ ∧ ‖σ (q t)‖ = ‖q t‖ ∧
      d t ≠ 0 ∧ q t ≠ 0 ∧ σ (q t) ≠ 0 ∧ ‖σ (q t) / d t‖ = 1 := by

  have stable (a b : K) (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
    apply le_antisymm
    · calc
        ‖a‖ = ‖a - b + b‖ := by rw [sub_add_cancel]
        _ ≤ _ := (ultra _ _).trans (max_le h.le le_rfl)
    · have H := ultra (b - a) a
      rw [sub_add_cancel, norm_sub_rev b a] at H
      exact (le_max_iff.mp H).resolve_left (not_le.mpr h)
  obtain ⟨u, hu, hd⟩ := hd
  have D : ‖d t‖ = ‖t‖ := by rw [hd, norm_mul, hu, mul_one]
  have Q := stable _ _ hq
  have S := stable _ _ hs
  have T : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
  refine ⟨D, Q, S, norm_ne_zero_iff.mp (D ▸ T : ‖d t‖ ≠ 0), ?_, ?_, ?_⟩
  · exact norm_ne_zero_iff.mp (by rw [Q]; exact T)
  · exact norm_ne_zero_iff.mp (by rw [S, Q]; exact T)
  · rw [norm_div, S, Q, D, div_self T]
end Q484.Height
