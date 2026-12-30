import Q484.Unnumbered.AppAPriceN6

namespace Q484.Tensor
open Q484.Stopping Filter Asymptotics
open scoped Classical

theorem u27FWGridSubsequenceGrowth : ∀ {κ : Type} [Fintype κ] [DecidableEq κ]
    {m : ℕ → ℕ} {H : ℕ → ℤ} (grid : ℕ → Finset ℤ)
    (passes : ℕ → ℤ → Prop)
    (growth : ∀ δ : ℝ, 0 < δ → ∀ (t : ℕ → ℕ), StrictMono t →
      ∀ (z : ℕ → ℤ), (∀ i, z i ∈ grid (t i)) → (∀ i, passes (t i) (z i)) →
      ∀ (p : ∀ i, FWSideTest κ (m (t i)) (z i) (H (t i))),
        (∀ i, (m (t i) : ℝ)^δ < (p i).scale) →
        (fun i => Real.log ((p i).B : ℝ)) =o[atTop] (fun i => Real.log (p i).scale)),
    ∀ δ : ℝ, 0 < δ → ∀ᶠ t in atTop, ∀ z ∈ grid t, passes t z →
      ∀ p : FWSideTest κ (m t) z (H t),
        p.scale ≤ (m t : ℝ)^δ ∨ (p.B : ℝ) ≤ p.scale ^ δ := by
  intro κ _ _ m H grid passes growth δ hδ
  by_contra h
  rw [← frequently_not] at h
  obtain ⟨t, ht, bad⟩ := extraction_of_frequently_atTop h
  push_neg at bad
  choose z hz hpass p hscale hb using bad
  have hsmall := growth δ hδ t ht z hz hpass p hscale
  obtain ⟨i, hi⟩ := (hsmall.bound hδ).exists
  change ‖Real.log ((p i).B : ℝ)‖ ≤ δ * ‖Real.log (p i).scale‖ at hi
  have hp := zero_lt_one.trans (p i).large
  have hpos := Real.rpow_pos_of_pos hp δ
  have hlog := Real.log_lt_log hpos (hb i)
  rw [Real.log_rpow hp] at hlog
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.log_pos (p i).large)] at hi
  exact (not_lt_of_ge ((le_abs_self _).trans hi)) hlog

end Q484.Tensor
