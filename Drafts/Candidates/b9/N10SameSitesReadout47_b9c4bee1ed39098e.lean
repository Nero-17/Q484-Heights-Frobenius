import Q484.ExtensionsFull.Frob
import Q484.ExtensionsFull.Choose
import Q484.OnePlaceFull.Weight
open Q484.ExtensionsFull Q484.OnePlaceFull Q484.Criterion Q484.Tensor Q484.Smooth Q484.Spectral Q484.Compression Q484.TraceFull Q484.Quant
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem Q484.ExtensionsFull.n10SameSitesReadout47 :
    ∀ {K F V L : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [FiniteDimensional K F] [Algebra K ℂ]
    {H b N s copies rep digits ρ : ℕ} {B cap err P R β η : ℝ}
    (places : Finset V) (sample : V → L → SliceArray H b N s F)
    (sep : ∀ σ ∈ fixedSet K F, conjEmbedding σ ∉ fixedSet K F)
    (reg : ∀ v ∈ places, ∀ i (φ : F →ₐ[K] ℂ),
      RegisterModel (Fin H) (Fin rep) H b N s copies digits ρ B cap err
        ((sample v i).map (φ.restrictScalars ℚ)))
    (herr₀ : 0 ≤ err)
    (herr : Real.sqrt (Fintype.card (ReadIndex H b N s)) * err ≤
      (2:ℝ)^(-(P * R^(β+η+4)))),
    ∃ Y : V → L → (F →ₐ[ℚ] ℂ) → SliceArray H b N s ℂ,
      ∀ v ∈ places, ∀ i σ, represented (fixedSet K F) σ →
        RegisterModel (Fin H) (Fin rep) H b N s copies digits ρ B cap 0 (Y v i σ) ∧
        (∀ a c, ‖σ (sample v i a c) - Y v i σ a c‖ ≤ err) ∧
        (∀ a c, sliceRead H b N s a c (sliceVector ((sample v i).map σ)) =
          σ (sample v i a c)) ∧
        (∀ a c, sliceRead H b N s a c (sliceVector (Y v i (conjEmbedding σ))) =
          star (sliceRead H b N s a c (sliceVector (Y v i σ)))) ∧
        ‖sliceVector ((sample v i).map σ) - sliceVector (Y v i σ)‖ ≤
          (2:ℝ)^(-(P * R^(β+η+4))) := by
  intro K F V L _ _ _ _ _ _ _ H b N s copies rep digits ρ B cap err P R β η places sample sep reg herr₀ herr
  have fixed : ∀ v ∈ places, ∀ i σ, σ ∈ fixedSet K F →
      RegisterModel (Fin H) (Fin rep) H b N s copies digits ρ B cap err
        ((sample v i).map σ) := by
    intro v hv i σ hσ
    obtain ⟨φ, _, rfl⟩ := Finset.mem_image.mp hσ
    exact reg v hv i φ
  obtain ⟨Y,hy,hmodel⟩ := choose_models places sample (fun _ _ => fixedSet K F)
    (fun _ _ _ => sep) fixed
  refine ⟨Y, ?_⟩
  intro v hv i σ hσ
  obtain ⟨exactModel,entry⟩ := hmodel v hv i σ hσ
  refine ⟨exactModel,entry,?_,?_,?_⟩
  · intro a c
    rw [sliceRead_apply]
    rfl
  · intro a c
    rw [sliceRead_apply,sliceRead_apply,hy v hv i σ hσ]
  · exact (sliceVector_error _ _ herr₀ entry).trans herr
