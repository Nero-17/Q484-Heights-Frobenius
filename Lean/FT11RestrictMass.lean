import Mathlib

open scoped Classical
namespace Q484.OnePlaceFull

theorem ft11RestrictMass
    (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (σ₀ : K →ₐ[ℚ] ℂ) (R η : ℝ) (hR : 0 < R) :
    let extensions := Finset.univ.filter (fun σ : K →ₐ[ℚ] ℂ =>
      ∀ x ∈ Set.range (algebraMap F K), σ x = σ₀ x)
    extensions.card = Module.finrank F K →
      (∑ _σ ∈ extensions, (2 : ℝ) / (Module.finrank ℚ K : ℝ)) =
        2 / (Module.finrank ℚ F : ℝ) ∧
      (R ^ (-η) ≤ ∑ _σ ∈ extensions, (2 : ℝ) / (Module.finrank ℚ K : ℝ) ↔
        (Module.finrank ℚ F : ℝ) ≤ 2 * R ^ η) := by
  intro extensions hc
  have hF : 0 < (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast (show 0 < Module.finrank ℚ F from Module.finrank_pos)
  have hK : 0 < (Module.finrank F K : ℝ) := by
    exact_mod_cast (show 0 < Module.finrank F K from Module.finrank_pos)
  have hsum : (∑ _σ ∈ extensions, (2 : ℝ) / (Module.finrank ℚ K : ℝ)) =
      2 / (Module.finrank ℚ F : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, hc, ← Module.finrank_mul_finrank ℚ F K, Nat.cast_mul]
    field_simp
  refine ⟨hsum, ?_⟩
  rw [hsum, Real.rpow_neg hR.le, ← one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hR η) hF,
    one_mul]

end Q484.OnePlaceFull
