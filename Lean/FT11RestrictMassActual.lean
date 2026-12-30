import FT11RestrictEmb
import FT11RestrictMass

open scoped Classical
namespace Q484.OnePlaceFull

theorem ft11RestrictMassActual
    (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (σ₀ : K →ₐ[ℚ] ℂ) (R η : ℝ) (hR : 0 < R) :
    let extensions := Finset.univ.filter (fun σ : K →ₐ[ℚ] ℂ =>
      ∀ x ∈ Set.range (algebraMap F K), σ x = σ₀ x)
    (∑ _σ ∈ extensions, (2 : ℝ) / (Module.finrank ℚ K : ℝ)) =
        2 / (Module.finrank ℚ F : ℝ) ∧
      (R ^ (-η) ≤ ∑ _σ ∈ extensions, (2 : ℝ) / (Module.finrank ℚ K : ℝ) ↔
        (Module.finrank ℚ F : ℝ) ≤ 2 * R ^ η) := by
  exact ft11RestrictMass F K σ₀ R η hR (ft11RestrictEmb F K σ₀).2.2

end Q484.OnePlaceFull
