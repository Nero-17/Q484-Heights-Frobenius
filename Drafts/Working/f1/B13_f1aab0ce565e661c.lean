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
    apply le_antisymm
    · simpa only [sub_add_cancel] using (ultra (a-b) b).trans (max_le h.le le_rfl)
    · have h' := ultra (b-a) a
      rw [sub_add_cancel, norm_sub_rev] at h'
      exact (le_max_iff.mp h').resolve_left (not_le.mpr h)
  obtain ⟨u, hu, hdu⟩ := hd
  have hd' : ‖d t‖ = ‖t‖ := by rw [hdu, norm_mul, hu, mul_one]
  have hq' := aux _ _ hq
  have hs' := aux _ _ hs
  have hn := norm_ne_zero_iff.mpr ht
  refine ⟨hd', hq', hs', ?_, ?_, ?_, ?_⟩
  · exact norm_ne_zero_iff.mp (hd'.symm ▸ hn : ‖d t‖ ≠ 0)
  · exact norm_ne_zero_iff.mp (by rw [hq']; exact hn)
  · exact norm_ne_zero_iff.mp (by rw [hs', hq']; exact hn)
  · rw [norm_div, hs', hq', hd', div_self hn]
end Q484.Height
