import Q484.Compression.PhysicalWordDimensionData

namespace Q484.Criterion

theorem u29PhysicalFinRegisterAlignment : ∀ (Aux Core Rep Active : Type) [Fintype Aux] [Fintype Core] [Fintype Rep] [Fintype Active]
  (rows N ℓ U : ℕ) (y : ℝ),
  Q484.Criterion.PhysicalWordSizes (Fintype.card Rep) Aux Core rows N ℓ U y →
  Fintype.card Active = Q484.Tensor.uniformActive (N^rows) (Fintype.card Rep) (U*((Q484.Smooth.waveIndices y).card+1)) →
  Q484.Criterion.PhysicalWordSizes (Fintype.card (Fin (Fintype.card Rep))) Aux (Fin (Fintype.card Core)) rows N ℓ U y ∧
  Fintype.card Active = Q484.Tensor.uniformActive (N^rows) (Fintype.card (Fin (Fintype.card Rep))) (U*((Q484.Smooth.waveIndices y).card+1)) ∧
  Fintype.card Core = Fintype.card (Fin (Fintype.card Core)) ∧
  ⌊(Fintype.card Active : ℝ)*Fintype.card Rep*Fintype.card Core*((U:ℝ)^500)⁻¹⌋₊ =
  ⌊(Fintype.card Active : ℝ)*Fintype.card (Fin (Fintype.card Rep))*Fintype.card (Fin (Fintype.card Core))*((U:ℝ)^500)⁻¹⌋₊ := by
  intro Aux Core Rep Active _ _ _ _ rows N ℓ U y physical active
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [PhysicalWordSizes, Fintype.card_prod, Fintype.card_fin] using physical
  · simpa only [Fintype.card_fin] using active
  · exact (Fintype.card_fin _).symm
  · simp only [Fintype.card_fin]

end Q484.Criterion
