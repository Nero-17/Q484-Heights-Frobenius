import JMapBridgeN10WeightedSiteSelection
import JMapBridgeN10CanonicalTensorDen
import N10RepresentativeReadPacket

namespace Q484.ExtensionsFull
open Q484.Smooth Q484.Local Q484.TraceFull NumberField
open scoped NumberField Classical
set_option maxHeartbeats 1500000

theorem ft10PlacesDen {F L X : Type} [Field F] [NumberField F] [Fintype L]
    (places : Finset (Ideal (𝓞 F))) (R C : ℝ)
    (S : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ))
    (hf : ∀ v ∈ places, ∀ j σ, σ ∈ S v j → conjEmbedding σ ≠ σ)
    (hw : ∀ v ∈ places, ∀ j, R ^ (-C) * (Module.finrank ℚ F : ℝ) ≤
      ((S v j ∪ (S v j).image conjEmbedding).card : ℝ)) :
    ∃ reps : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ),
      (∀ v ∈ places, ∀ j, reps v j ⊆ S v j) ∧
      (∀ v ∈ places, ∀ j, Disjoint (reps v j) ((reps v j).image conjEmbedding)) ∧
      (∀ v ∈ places, ∀ j, reps v j ∪ (reps v j).image conjEmbedding =
        S v j ∪ (S v j).image conjEmbedding) ∧
      (∀ v ∈ places, ∀ j, R ^ (-C) * (Module.finrank ℚ F : ℝ) ≤ 2 * ((reps v j).card : ℝ)) ∧
      ∀ (sample : ↥places → L → X → F) (den : ↥places → L → Ideal (𝓞 F)),
        (∀ v j, den v j = maximalDen (sample v j)) →
        (∀ v j, den v j ≠ ⊥) →
        let G := ∏ v : ↥places, ∏ j, den v j
        G ≠ ⊥ ∧ (∀ v j, G ≤ maximalDen (sample v j)) ∧
        ∀ (p : ℕ) (v : Fin p → ↥places) (j : Fin p → L) (x : Fin p → X),
          IdealClears (G ^ p) (∏ i, sample (v i) (j i) (x i)) := by
  obtain ⟨reps, hsub, hdis, hcover, _, hweight, _⟩ :=
    n10WeightedSiteSelection places R C S hf hw
  refine ⟨reps, hsub, hdis, hcover, hweight, ?_⟩
  intro sample den heq hn G
  have hle : ∀ v j, G ≤ maximalDen (sample v j) := by
    intro v j
    rw [← heq v j]
    exact Ideal.dvd_iff_le.mp (dvd_trans
      (Finset.dvd_prod_of_mem (den v) (Finset.mem_univ j))
      (Finset.dvd_prod_of_mem (fun u => ∏ l, den u l) (Finset.mem_univ v)))
  refine ⟨?_, hle, ?_⟩
  · change (∏ v : ↥places, ∏ j, den v j) ≠ 0
    exact Finset.prod_ne_zero_iff.mpr fun v _ =>
      Finset.prod_ne_zero_iff.mpr fun j _ => hn v j
  · intro p v j x
    exact idealClearsFinProduct _ (fun i =>
      (maximalDen_clears (sample (v i) (j i)) (x i)).restrict (hle (v i) (j i)))

end Q484.ExtensionsFull
