import FT11RestrictMassActual
import FT11FixedFieldRadius

open Filter
open scoped Classical
namespace Q484.OnePlaceFull

theorem ft11PositiveRadiusActual
    (F : Type) [Field F] [NumberField F] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (η : ℝ) (hη : 0 ≤ η) :
    ∀ᶠ j in atTop, ∀ (K : Type) [Field K] [NumberField K] [Algebra F K]
      (σ₀ : K →ₐ[ℚ] ℂ),
      let extensions := Finset.univ.filter (fun σ : K →ₐ[ℚ] ℂ =>
        ∀ x ∈ Set.range (algebraMap F K), σ x = σ₀ x)
      (R j ^ (-η) ≤ ∑ _σ ∈ extensions, (2 : ℝ) / (Module.finrank ℚ K : ℝ) ↔
        0 < η ∨ Module.finrank ℚ F ≤ 2) := by
  filter_upwards [ft11FixedFieldRadius F R hR η hη,
    hR.eventually (eventually_gt_atTop 0)] with j hj hpos
  intro K _ _ _ σ₀
  exact hj K σ₀ (ft11RestrictMassActual F K σ₀ (R j) η hpos).2

end Q484.OnePlaceFull
