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

  have near : ∀ a b : K, ‖a - b‖ < ‖b‖ → ‖a‖ = ‖b‖ := by
    intro a b h
    apply le_antisymm
    · simpa using (ultra (a-b) b).trans (max_le h.le le_rfl)
    · by_contra! hlt
      have h' := (ultra (b-a) a).trans_lt (max_lt (by rwa [norm_sub_rev]) hlt)
      simpa using h'
  obtain ⟨u, hu, hd'⟩ := hd
  have h1 : ‖d t‖ = ‖t‖ := by rw [hd', norm_mul, hu, mul_one]
  have h2 := near _ _ hq
  have h3 := near _ _ hs
  have hn : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
  refine ⟨h1, h2, h3, norm_ne_zero_iff.mp (h1 ▸ ?_), norm_ne_zero_iff.mp ?_, norm_ne_zero_iff.mp ?_, ?_⟩
  · exact hn
  · rwa [h2]
  · rwa [h3, h2]
  · rw [norm_div, h3, h2, h1, div_self hn]
end Q484.Height
