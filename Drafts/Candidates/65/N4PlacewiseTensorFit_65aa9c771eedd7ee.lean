import Q484.ExtensionsFull.NodeObstruction

open Q484.Smooth Q484.Tensor Q484.Readout Q484.Criterion Q484.Spectral
open scoped NumberField Classical

theorem Q484.ExtensionsFull.n4PlacewiseTensorFit :
open Q484.Smooth Q484.Tensor Q484.Readout Q484.Criterion Q484.Spectral in
open scoped NumberField Classical in
∀ {F L : Type} [Field F] [NumberField F] [Fintype L]
  (places : Finset (Ideal (𝓞 F))) (K : ↥places → Type) [∀ v, NormedField (K v)]
  (embed : ∀ v, F →+* K v) (n m N ℓ t : ℕ) (scale : ℝ)
  (original : Matrix (Fin 3 → Fin (m*ℓ) → Fin 2) (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))) F)
  (samples : Ideal (𝓞 F) → L → SliceArray n m N ℓ F),
  let J := (Fin t → Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin t → Fin 2 → Fin (Fintype.card (sliceData n m N ℓ)))
  (∀ v : ↥places, ∃ c : L → K v,
    ‖(fun z : J => (∏ k, embed v (original (z.1 k) (z.2 k))) -
      ∑ i, c i * ∏ k, embed v (readMatrix (samples v.val i) (z.1 k,z.2 k)))‖ ≤ (2 : ℝ)^(-scale)) ↔
  ∃ coeff : ∀ v, L → K v, ∀ (v : ↥places) (z : J),
    ‖embed v (∏ k, original (z.1 k) (z.2 k)) -
      ∑ i, coeff v i * embed v (∏ k, readMatrix (samples v.val i) (z.1 k,z.2 k))‖ ≤
      (2 : ℝ)^(-scale) := by
  intro F L _ _ _ places K _ embed n m N ℓ t scale original samples J
  constructor
  · intro h
    choose coeff hcoeff using h
    refine ⟨coeff, ?_⟩
    intro v z
    have hz := (norm_le_pi_norm _ z).trans (hcoeff v)
    simpa only [map_prod] using hz
  · rintro ⟨coeff, hcoeff⟩ v
    refine ⟨coeff v, ?_⟩
    apply (pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)^(-scale))).mpr
    intro z
    simpa only [map_prod] using hcoeff v z
