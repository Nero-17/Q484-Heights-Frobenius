import Q484.OneEquation.GridSupply
import Q484.ExtensionsFull.Paired
import Q484N12GridOrbitHover

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

theorem Q484.OneEquation.n12OrbitRepresentativeWeight :
open Q484.Quant Q484.Criterion Q484.Scales in
open scoped Classical NumberField in
∀ {L K Vars : Type} [Field L] [Field K] [NumberField L] [NumberField K]
  [Algebra L K] [IsScalarTower ℚ L K] [Algebra L ℂ] [FiniteDimensional L K]
  {sz : ℕ} (m : ℕ) (ηWeight : ℝ) (imag : L) (himag : imag ^ 2 = -1)
  (places : Finset (Ideal (𝓞 K))) (σ₀ : K →ₐ[ℚ] ℂ)
  (hσ₀ : ∀ x : L, σ₀ (algebraMap L K x) = algebraMap L ℂ x)
  (bad : Ideal (𝓞 K) → (Vars → Fin sz) → Finset (K ≃ₐ[L] K)),
  let reps := fun v i => (bad v i).image (orbitEmbedding σ₀)
  let full := Finset.univ.image (fun φ : K →ₐ[L] ℂ => φ.restrictScalars ℚ)
  ∀ v ∈ places, ∀ i : Vars → Fin sz,
    (∀ φ ∈ reps v i, conjEmbedding φ ∉ reps v i) ∧
    (reps v i).card = (bad v i).card ∧
    ((smoothR m) ^ (-ηWeight) * (Module.finrank ℚ K : ℝ) ≤ 2 * ((reps v i).card : ℝ) ↔
      (smoothR m) ^ (-ηWeight) * (Module.finrank ℚ L : ℝ) * (Module.finrank L K : ℝ) ≤
        2 * ((bad v i).card : ℝ)) ∧
    (reps v i = full →
      (smoothR m) ^ (-ηWeight) * (Module.finrank ℚ L : ℝ) ≤ 2 →
      (smoothR m) ^ (-ηWeight) * (Module.finrank ℚ K : ℝ) ≤ 2 * ((reps v i).card : ℝ)) := by
  classical
  intro L K Vars _ _ _ _ _ _ _ _ sz m ηWeight imag himag places σ₀ hσ₀ bad
  intro reps full v hv i
  have hx : star (algebraMap L ℂ imag) ≠ algebraMap L ℂ imag := by
    have h : algebraMap L ℂ imag ^ 2 = Complex.I ^ 2 := by
      rw [← map_pow, himag, map_neg, map_one, Complex.I_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h <;>
      rw [h] <;> intro he <;> have := congrArg Complex.im he <;> norm_num at this
  have hc : (reps v i).card = (bad v i).card :=
    Finset.card_image_of_injective _ (Q484.Quant.orbitEmbedding_injective σ₀)
  refine ⟨?_, hc, ?_, ?_⟩
  · intro φ hφ hconj
    have agree (ψ : K →ₐ[ℚ] ℂ) (hψ : ψ ∈ reps v i) :
        ψ (algebraMap L K imag) = algebraMap L ℂ imag :=
      DFunLike.congr_fun
        (Q484.OneEquation.n12_grid_orbit_hover places σ₀ hσ₀ bad v hv i ψ hψ) imag
    have e := agree _ hconj
    change star (φ (algebraMap L K imag)) = algebraMap L ℂ imag at e
    rw [agree φ hφ] at e
    exact hx e
  · rw [hc, ← Module.finrank_mul_finrank ℚ L K, Nat.cast_mul, ← mul_assoc]
  · intro hfull hbase
    rw [hfull]
    exact (Q484.ExtensionsFull.fixedRepresentatives (K := K) imag hx hbase).2
