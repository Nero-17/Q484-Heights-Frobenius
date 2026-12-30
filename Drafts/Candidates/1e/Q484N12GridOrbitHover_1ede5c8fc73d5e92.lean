import Q484.Quant.Galois
namespace Q484.OneEquation
open Q484.Quant
open scoped Classical NumberField

theorem n12_grid_orbit_hover : 
∀ {L K Vars : Type} [Field L] [Field K] [NumberField L] [NumberField K]
  [Algebra L K] [IsScalarTower ℚ L K] [Algebra L ℂ] {sz : ℕ}
  (places : Finset (Ideal (𝓞 K))) (σ₀ : K →ₐ[ℚ] ℂ)
  (hσ₀ : ∀ x : L, σ₀ (algebraMap L K x) = algebraMap L ℂ x)
  (bad : Ideal (𝓞 K) → (Vars → Fin sz) → Finset (K ≃ₐ[L] K)),
  let reps := fun v i => (bad v i).image (orbitEmbedding σ₀)
  ∀ v ∈ places, ∀ i, ∀ φ ∈ reps v i,
    φ.toRingHom.comp (algebraMap L K) = algebraMap L ℂ := by
  intro L K Vars _ _ _ _ _ _ _ sz places σ₀ hσ₀ bad reps v hv i φ hφ
  obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hφ
  apply RingHom.ext
  intro x
  change σ₀ (g (algebraMap L K x)) = algebraMap L ℂ x
  rw [g.commutes, hσ₀]

end Q484.OneEquation
