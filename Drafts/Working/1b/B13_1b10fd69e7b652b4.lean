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
  have aux : ∀ x y : K, ‖x - y‖ < ‖y‖ → ‖x‖ = ‖y‖ := by
    intro x y h
    have h1 := ultra (x - y) y
    rw [sub_add_cancel, max_eq_right h.le] at h1
    have h2 := ultra (y - x) x
    rw [sub_add_cancel, norm_sub_rev y x] at h2
    exact le_antisymm h1 (le_of_not_gt fun h3 => (max_lt h h3).not_ge h2)
  obtain ⟨u, hu, hd'⟩ := hd
  have h1 : ‖d t‖ = ‖t‖ := by rw [hd', norm_mul, hu, mul_one]
  have h2 := aux _ _ hq
  have h3 := aux _ _ hs
  have hp := norm_pos_iff.mpr ht
  refine ⟨h1, h2, h3, norm_pos_iff.mp (h1.symm ▸ hp), ?_, ?_, ?_⟩
  · exact norm_pos_iff.mp (by rw [h2]; exact hp)
  · exact norm_pos_iff.mp (by rw [h3, h2]; exact hp)
  · rw [norm_div, h3, h2, h1, div_self hp.ne']
end Q484.Height
