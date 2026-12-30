import Mathlib

open Filter
open scoped Classical
namespace Q484.OnePlaceFull

theorem ft11FixedFieldRadius
    (F : Type) [Field F] [NumberField F] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (η : ℝ) (hη : 0 ≤ η) :
    ∀ᶠ j in atTop, ∀ (K : Type) [Field K] [NumberField K] [Algebra F K]
      (σ₀ : K →ₐ[ℚ] ℂ),
      let extensions := Finset.univ.filter (fun σ : K →ₐ[ℚ] ℂ =>
        ∀ x ∈ Set.range (algebraMap F K), σ x = σ₀ x)
      (R j ^ (-η) ≤ ∑ _σ ∈ extensions, (2 : ℝ) / (Module.finrank ℚ K : ℝ) ↔
        (Module.finrank ℚ F : ℝ) ≤ 2 * R j ^ η) →
      (R j ^ (-η) ≤ ∑ _σ ∈ extensions, (2 : ℝ) / (Module.finrank ℚ K : ℝ) ↔
        0 < η ∨ Module.finrank ℚ F ≤ 2) := by
  rcases hη.eq_or_lt with h | h
  · subst η
    filter_upwards with j
    intro K _ _ _ σ₀ extensions hmass
    rw [hmass]
    simp
  · have hg : Tendsto (fun j => R j ^ η) atTop atTop :=
      (tendsto_rpow_atTop h).comp hR
    filter_upwards [hg.eventually (eventually_ge_atTop (Module.finrank ℚ F : ℝ))] with j hj
    intro K _ _ _ σ₀ extensions hmass
    rw [hmass]
    exact iff_of_true (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ F)]) (Or.inl h)

end Q484.OnePlaceFull
