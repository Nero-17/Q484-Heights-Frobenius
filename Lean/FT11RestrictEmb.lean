import Mathlib

open scoped Classical
namespace Q484.OnePlaceFull

theorem ft11RestrictEmb
    (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (σ₀ : K →ₐ[ℚ] ℂ) :
    letI : Algebra F ℂ := (σ₀.toRingHom.comp (algebraMap F K)).toAlgebra
    let extensions := Finset.univ.filter (fun σ : K →ₐ[ℚ] ℂ =>
      ∀ x ∈ Set.range (algebraMap F K), σ x = σ₀ x)
    Function.Injective (fun ρ : K →ₐ[F] ℂ => ρ.toRingHom.toRatAlgHom) ∧
      Finset.univ.image (fun ρ : K →ₐ[F] ℂ => ρ.toRingHom.toRatAlgHom) = extensions ∧
      extensions.card = Module.finrank F K := by
  let : Algebra F ℂ := (σ₀.toRingHom.comp (algebraMap F K)).toAlgebra
  let extensions := Finset.univ.filter (fun σ : K →ₐ[ℚ] ℂ =>
    ∀ x ∈ Set.range (algebraMap F K), σ x = σ₀ x)
  have hinj : Function.Injective (fun ρ : K →ₐ[F] ℂ => ρ.toRingHom.toRatAlgHom) := by
    intro ρ τ h
    exact AlgHom.ext fun x => DFunLike.congr_fun h x
  have himage : Finset.univ.image (fun ρ : K →ₐ[F] ℂ => ρ.toRingHom.toRatAlgHom) =
      extensions := by
    ext σ
    constructor
    · intro h
      obtain ⟨ρ, _, rfl⟩ := Finset.mem_image.mp h
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact ρ.commutes x
    · intro h
      have hfix := (Finset.mem_filter.mp h).2
      let ρ : K →ₐ[F] ℂ := ⟨σ.toRingHom, fun x => hfix _ ⟨x, rfl⟩⟩
      exact Finset.mem_image.mpr ⟨ρ, Finset.mem_univ _, AlgHom.ext fun _ => rfl⟩
  refine ⟨hinj, himage, ?_⟩
  change extensions.card = Module.finrank F K
  rw [← himage, Finset.card_image_of_injective _ hinj, Finset.card_univ, AlgHom.card F K ℂ]

end Q484.OnePlaceFull
