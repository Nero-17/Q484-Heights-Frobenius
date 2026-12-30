import FT11RestrictMassActual
import FT11FixedFieldRadius
import Q484.Scales.LogScale

open Filter Q484.Scales
open scoped Classical
namespace Q484.OnePlaceFull

theorem ft11PairScaleActual
    (F : Type) [Field F] [NumberField F] (M : ℕ → ℕ) (hm : Tendsto M atTop atTop)
    (η : ℝ) (hη : 0 ≤ η) (hbranch : 0 < η ∨ Module.finrank ℚ F ≤ 2) :
    ∀ᶠ j in atTop, ∀ (K : Type) [Field K] [NumberField K] [Algebra F K]
      (σ₀ : K →ₐ[ℚ] ℂ),
      let extensions := Finset.univ.filter (fun σ : K →ₐ[ℚ] ℂ =>
        ∀ x ∈ Set.range (algebraMap F K), σ x = σ₀ x)
      smoothR (M j) ^ (-η) ≤ ∑ _σ ∈ extensions, (2 : ℝ) / (Module.finrank ℚ K : ℝ) := by
  have hg : Tendsto (fun j => smoothR (M j)) atTop atTop := smooth_top.comp hm
  filter_upwards [ft11FixedFieldRadius F _ hg η hη,
    hg.eventually (eventually_gt_atTop 0)] with j hj hpos
  intro K _ _ _ σ₀
  exact (hj K σ₀ (ft11RestrictMassActual F K σ₀ (smoothR (M j)) η hpos).2).mpr hbranch

end Q484.OnePlaceFull
