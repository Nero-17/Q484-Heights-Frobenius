import FT11ActualConj
import FT11RestrictMassActual
import FT11FixedFieldRadius
import Q484.Scales.LogScale

open Filter Q484.Scales
open scoped Classical
namespace Q484.OnePlaceFull

theorem ft11PairFamilyActual
    (F : Type) [Field F] [NumberField F] (i : F) (hi : i ^ 2 = -1)
    (σ : F →ₐ[ℚ] ℂ) (M : ℕ → ℕ) (hm : Tendsto M atTop atTop)
    (η : ℝ) (hη : 0 ≤ η) (hbranch : 0 < η ∨ Module.finrank ℚ F ≤ 2) :
    ∀ᶠ j in atTop, ∀ (K : Type) [Field K] [NumberField K] [Algebra F K]
      (σ₀ : K →ₐ[ℚ] ℂ), (∀ x : F, σ₀ (algebraMap F K x) = σ x) →
      let base := Set.range (algebraMap F K)
      let extensions := Finset.univ.filter (fun ρ : K →ₐ[ℚ] ℂ =>
        ∀ x ∈ base, ρ x = σ₀ x)
      (∃ x ∈ base, star (σ₀ x) ≠ σ₀ x) ∧
      smoothR (M j) ^ (-η) ≤ (∑ _ρ ∈ extensions, (2 : ℝ) / (Module.finrank ℚ K : ℝ)) ∧
      (∀ P : (K →ₐ[ℚ] ℂ) → Prop, (∀ ρ ∈ extensions, P ρ) ↔
        ∀ ρ : K →ₐ[ℚ] ℂ, (∀ x : F, ρ (algebraMap F K x) = σ x) → P ρ) := by
  have hg : Tendsto (fun j => smoothR (M j)) atTop atTop := smooth_top.comp hm
  filter_upwards [ft11FixedFieldRadius F _ hg η hη] with j hj
  intro K _ _ _ σ₀ hσ₀ base extensions
  refine ⟨(ft11ActualConj F K i hi σ).1 σ₀ hσ₀,
    (hj K σ₀ (ft11RestrictMassActual F K σ₀ (smoothR (M j)) η (smoothR_pos (M j))).2).mpr hbranch, ?_⟩
  intro P
  constructor
  · intro hp ρ hρ
    apply hp ρ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (hρ x).trans (hσ₀ x).symm
  · intro hp ρ hρ
    apply hp ρ
    intro x
    exact ((Finset.mem_filter.mp hρ).2 _ ⟨x, rfl⟩).trans (hσ₀ x)

end Q484.OnePlaceFull
