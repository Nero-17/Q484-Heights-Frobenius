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
  have aux : ∀ a b : K, ‖a - b‖ < ‖b‖ → ‖a‖ = ‖b‖ := by
    intro a b h
    have h₁ := ultra (a-b) b
    rw [sub_add_cancel] at h₁
    have h₂ := ultra (b-a) a
    rw [sub_add_cancel, norm_sub_rev b a] at h₂
    exact le_antisymm (h₁.trans (max_le h.le le_rfl)) (le_of_not_gt fun hw => (not_lt_of_ge h₂) (max_lt h hw))
  obtain ⟨u,hu,hd'⟩ := hd
  have hd₁ : ‖d t‖ = ‖t‖ := by rw [hd', norm_mul, hu, mul_one]
  have hq₁ := aux _ _ hq
  have hs₁ := aux _ _ hs
  have hn := norm_ne_zero_iff.mpr ht
  refine ⟨hd₁,hq₁,hs₁, norm_ne_zero_iff.mp ?_, norm_ne_zero_iff.mp ?_, norm_ne_zero_iff.mp ?_, ?_⟩
  · rwa [hd₁]
  · rwa [hq₁]
  · rwa [hs₁,hq₁]
  · rw [norm_div, hs₁, hq₁, hd₁, div_self hn]
end Q484.Height
