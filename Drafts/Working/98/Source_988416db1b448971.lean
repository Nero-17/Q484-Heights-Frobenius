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

  have aux (a b : K) (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
    have ha := ultra (a - b) b
    rw [sub_add_cancel, max_eq_right h.le] at ha
    have hb := ultra (b - a) a
    rw [sub_add_cancel, norm_sub_rev b a] at hb
    exact le_antisymm ha ((le_max_iff.mp hb).resolve_left (not_le.mpr h))
  obtain ⟨u, hu, hd'⟩ := hd
  have hdv : ‖d t‖ = ‖t‖ := by rw [hd', norm_mul, hu, mul_one]
  have hqv := aux _ _ hq
  have hsv := aux _ _ hs
  have hn : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
  refine ⟨hdv, hqv, hsv, norm_ne_zero_iff.mp ?_, norm_ne_zero_iff.mp ?_, norm_ne_zero_iff.mp ?_, ?_⟩
  · exact hdv.symm ▸ hn
  · rw [hqv]; exact hn
  · rw [hsv, hqv]; exact hn
  · rw [norm_div, hsv, hqv, hdv, div_self hn]

end Q484.Height
