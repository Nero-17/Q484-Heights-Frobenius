import Q484.ExtensionsFull.Trace

open Q484.ExtensionsFull Q484.Quant Q484.Tensor Q484.Criterion Q484.Spectral Q484.Smooth Q484.Readout
open scoped NumberField Classical

theorem Q484.TraceFull.n4IdealExtendTensorFit : ∀ {F : Type} [Field F] [NumberField F] {n m N ℓ t M : ℕ}
  (places : Finset (Ideal (𝓞 F))) (K : ↥places → Type) [∀ v, NormedField (K v)]
  (embed : ∀ v, F →+* K v) (count : ↥places → ℕ)
  (raw : ∀ v, Fin (count v) → SliceArray n m N ℓ F × Ideal (𝓞 F))
  (coeff : ∀ v, Fin (count v) → K v)
  (padded : ↥places → Fin M → SliceArray n m N ℓ F × Ideal (𝓞 F))
  (weights : ∀ v, Fin M → K v)
  (same : ∀ v (eval : SliceArray n m N ℓ F × Ideal (𝓞 F) → K v),
    (∑ j, weights v j * eval (padded v j)) = ∑ i, coeff v i * eval (raw v i)),
  ∃ (sample : Ideal (𝓞 F) → Fin M → SliceArray n m N ℓ F)
    (den : Ideal (𝓞 F) → Fin M → Ideal (𝓞 F)),
    (∀ v : ↥places, ∀ j, (sample v.val j, den v.val j) = padded v j) ∧
    ∀ v : ↥places,
    ∀ original : Matrix (Fin 3 → Fin (m*ℓ) → Fin 2) (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))) F,
    (fun z : (Fin t → Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin t → Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))) =>
      (∏ k, embed v (original (z.1 k) (z.2 k))) -
      ∑ j, weights v j * ∏ k, embed v (readMatrix (sample v.val j) (z.1 k,z.2 k))) =
    (fun z : (Fin t → Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin t → Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))) =>
      (∏ k, embed v (original (z.1 k) (z.2 k))) -
      ∑ i, coeff v i * ∏ k, embed v (readMatrix (raw v i).1 (z.1 k,z.2 k))) := by
  classical
  intro F _ _ n m N ℓ t M places K _ embed count raw coeff padded weights same
  let extended : Ideal (𝓞 F) → Fin M → SliceArray n m N ℓ F × Ideal (𝓞 F) :=
    fun v j => if h : v ∈ places then padded ⟨v, h⟩ j else (0, ⊤)
  have onPlace (v : ↥places) (j : Fin M) : extended v.val j = padded v j := by
    unfold extended
    rw [dif_pos v.property]
  refine ⟨fun v j => (extended v j).1, fun v j => (extended v j).2, ?_, ?_⟩
  · intro v j
    exact onPlace v j
  · intro v original
    funext z
    simp only [onPlace v]
    exact congrArg (fun x : K v => (∏ k, embed v (original (z.1 k) (z.2 k))) - x)
      (same v (fun pair => ∏ k, embed v (readMatrix pair.1 (z.1 k, z.2 k))))
