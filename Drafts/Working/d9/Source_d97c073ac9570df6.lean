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
  have same : ∀ a b : K, ‖a - b‖ < ‖b‖ → ‖a‖ = ‖b‖ := by
    intro a b h
    have h1 := ultra (a-b) b
    rw [sub_add_cancel, max_eq_right h.le] at h1
    have h2 := ultra (b-a) a
    rw [sub_add_cancel, norm_sub_rev b a] at h2
    exact le_antisymm h1 (le_of_not_gt fun hn => (max_lt h hn).not_ge h2)
  obtain ⟨u, hu, hd'⟩ := hd
  have h1 : ‖d t‖ = ‖t‖ := by rw [hd', norm_mul, hu, mul_one]
  have h2 := same _ _ hq
  have h3 := same _ _ hs
  have ht' := norm_ne_zero_iff.mpr ht
  refine ⟨h1, h2, h3, norm_ne_zero_iff.mp ?_, norm_ne_zero_iff.mp ?_, norm_ne_zero_iff.mp ?_, ?_⟩
  · rwa [h1]
  · rwa [h2]
  · rwa [h3, h2]
  · rw [norm_div, h3, h2, h1, div_self ht']
end Q484.Height
