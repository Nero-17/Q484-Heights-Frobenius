import Q484.TraceFull.RawModel
import Q484.TraceFull.AsymSymbols
import Q484.Criterion.ConjugatePlaces
import Q484.TraceFull.Two

namespace Q484.TraceFull
open Filter
theorem u29SameScaleRawRegister : open Q484.TraceFull Q484.General Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Scales Filter NumberField Matrix in open scoped NumberField Classical in
(∀ {seq D : ℕ → ℕ} (paper : PaperScale seq D)
    {k : ℕ} (hk : 0 < k) (a b C : ℝ) (growth : ℕ),
    (∃ C₀ : ℕ, ∀ᶠ j in atTop,
      let stage := auxU k (seq j)
      let digits : ℕ := 2 ^ stage
      let B := (2 : ℝ) ^ (seq j ^ C₀)
      let P := precision a (seq j) (D j)
      let R := smoothR (seq j)
      let β := b + 2
      (∀ budget : ℝ, budget ≤ (2 : ℝ) ^ (seq j ^ growth) →
        budget + 2 / (2 : ℝ)^digits ≤ B ∧ budget ≤ 2^digits) ∧
      (2 : ℝ)^(P * R^(β + C + 2)) + 2 / (2 : ℝ)^digits ≤ B ∧
      (2 : ℝ)^(P * R^(β + C + 2)) ≤ 2^digits ∧
      ∀ {F L : Type} [Field F] [NumberField F]
        (places : Finset (Ideal (𝓞 F))) (reps : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ))
        (lift : Ideal (𝓞 F) → L → F),
        (∀ v ∈ places, ∀ i, ∀ σ ∈ Finset.univ.filter
          (fun σ => σ ∈ reps v i ∪ (reps v i).image Q484.Criterion.conjEmbedding),
          ‖σ (lift v i)‖ ≤ (2 : ℝ)^(P * R^(b + 2 + C + 2))) →
        ∀ v ∈ places, ∀ i, ∀ σ ∈ Finset.univ.filter
          (fun σ => σ ∈ reps v i ∪ (reps v i).image Q484.Criterion.conjEmbedding),
          ‖σ (lift v i)‖ + 2 / (2 : ℝ)^digits ≤ B ∧ ‖σ (lift v i)‖ ≤ 2^digits) →
    ∃ C₀ : ℕ, ∀ᶠ j in atTop,
      let stage := auxU k (seq j)
      let digits : ℕ := 2 ^ stage
      let B := (2 : ℝ) ^ (seq j ^ C₀)
      let P := precision a (seq j) (D j)
      let R := smoothR (seq j)
      let β := b + 2
      ((∀ budget : ℝ, budget ≤ (2 : ℝ) ^ (seq j ^ growth) →
        budget + 2 / (2 : ℝ)^digits ≤ B ∧ budget ≤ 2^digits) ∧
      (2 : ℝ)^(P * R^(β + C + 2)) + 2 / (2 : ℝ)^digits ≤ B ∧
      (2 : ℝ)^(P * R^(β + C + 2)) ≤ 2^digits ∧
      ∀ {F L : Type} [Field F] [NumberField F]
        (places : Finset (Ideal (𝓞 F))) (reps : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ))
        (lift : Ideal (𝓞 F) → L → F),
        (∀ v ∈ places, ∀ i, ∀ σ ∈ Finset.univ.filter
          (fun σ => σ ∈ reps v i ∪ (reps v i).image Q484.Criterion.conjEmbedding),
          ‖σ (lift v i)‖ ≤ (2 : ℝ)^(P * R^(b + 2 + C + 2))) →
        ∀ v ∈ places, ∀ i, ∀ σ ∈ Finset.univ.filter
          (fun σ => σ ∈ reps v i ∪ (reps v i).image Q484.Criterion.conjEmbedding),
          ‖σ (lift v i)‖ + 2 / (2 : ℝ)^digits ≤ B ∧ ‖σ (lift v i)‖ ≤ 2^digits) ∧
      ∀ {F L H I : Type} [Field F] [NumberField F] [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
        (n rows N ℓ A ρ : ℕ) (cap D' : ℝ) (hsize : cap ≤ (2 : ℝ)^(seq j ^ growth))
        (places : Finset (Ideal (𝓞 F)))
        (samples : Ideal (𝓞 F) → L → Matrix (sliceWords rows ℓ × sliceEndpoint n rows N ℓ) (sliceEndpoint n rows N ℓ) F)
        (reps : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ)),
        (∀ v ∈ places, ∀ i σ, σ ∈ reps v i →
          RawModel H I n rows N ℓ A ρ cap ((2:ℝ)^(-(P * R^(D'+1)))) ((samples v i).map σ)) →
        ∀ v ∈ places, ∀ i σ, σ ∈ reps v i →
          RegisterModel H I n rows N ℓ A digits ρ B cap ((2:ℝ)^(-(P * R^(D'+1)))) ((samples v i).map σ)) := by
  intro seq D paper k hk a b C growth hscale
  obtain ⟨C₀, stages⟩ := hscale
  refine ⟨C₀, stages.mono ?_⟩
  intro j hj
  refine ⟨hj, ?_⟩
  intro F L H I _ _ _ _ _ _ n rows N ℓ A ρ cap D' hsize places samples reps model v hv i σ hσ
  obtain ⟨hB, hd⟩ := hj.1 cap hsize
  exact rawModel_register hB hd (model v hv i σ hσ)
end Q484.TraceFull
