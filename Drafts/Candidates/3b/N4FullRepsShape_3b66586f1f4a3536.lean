import Q484.ExtensionsFull.VariableShape
import N4TotallyComplexReps

namespace Q484.ExtensionsFull

theorem n4FullRepsShape : ∀ {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyComplex F],
  ∃ S : Finset (F →ₐ[ℚ] ℂ),
    (∀ σ ∈ S, Q484.Criterion.conjEmbedding σ ∉ S) ∧
    (∀ σ : F →ₐ[ℚ] ℂ, Q484.ExtensionsFull.represented S σ) ∧
    (∀ radius η : ℝ, 1 ≤ radius → 0 ≤ η →
      radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤ 2 * (S.card : ℝ)) ∧
    ∀ {V L : Type} {n m N ℓ U : ℕ} {cap err : ℝ}
      (places : Finset V) (samples : V → L → Q484.ExtensionsFull.SliceArray n m N ℓ F),
      let valid := fun H I A ρ : ℕ =>
        0 < A ∧ 0 < I ∧ 0 < H ∧
        Real.logb 2 ((A:ℝ)*I*H) ≤ ((m*ℓ:ℕ):ℝ) + Real.logb 2 (Fintype.card (Q484.Smooth.sliceData n m N ℓ)) + 1/(U:ℝ)^201 ∧
        7 + 600 * Real.logb 2 U ≤ ((m*ℓ:ℕ):ℝ) - Real.logb 2 A - 2 * Real.logb 2 H ∧
        (ρ:ℝ) / ((A:ℝ)*I*H) ≤ ((U:ℝ)^500)⁻¹
      (∀ v ∈ places, ∀ i σ, σ ∈ S → ∃ H I A ρ : ℕ, valid H I A ρ ∧
        Q484.TraceFull.RawModel (Fin H) (Fin I) n m N ℓ A ρ cap err ((samples v i).map σ)) →
      ∃ core rep copies rank : V → L → (F →ₐ[ℚ] ℂ) → ℕ,
        (∀ v ∈ places, ∀ i σ,
          core v i (Q484.Criterion.conjEmbedding σ) = core v i σ ∧
          rep v i (Q484.Criterion.conjEmbedding σ) = rep v i σ ∧
          copies v i (Q484.Criterion.conjEmbedding σ) = copies v i σ ∧
          rank v i (Q484.Criterion.conjEmbedding σ) = rank v i σ) ∧
        (∀ v ∈ places, ∀ i σ, valid (core v i σ) (rep v i σ) (copies v i σ) (rank v i σ)) ∧
        ∀ v ∈ places, ∀ i σ, σ ∈ S →
          Q484.TraceFull.RawModel (Fin (core v i σ)) (Fin (rep v i σ)) n m N ℓ
            (copies v i σ) (rank v i σ) cap err ((samples v i).map σ) := by
  classical
  intro F _ _ _
  obtain ⟨S, sep, cover, _, weight⟩ := n4TotallyComplexReps (F := F) 1 le_rfl
  refine ⟨S, sep, cover, ?_, ?_⟩
  · intro radius η hr hη
    exact (mul_le_mul_of_nonneg_right
      (Real.rpow_le_one_of_one_le_of_nonpos hr (neg_nonpos.mpr hη))
      (Nat.cast_nonneg _)).trans weight
  · intro V L n m N ℓ U cap err places samples valid localModel
    obtain ⟨core, rep, copies, rank, stable, shape, model⟩ :=
      variableShape (cap := cap) (err := err) places samples (fun _ _ => S)
        (fun _ _ _ => sep) (threshold := 1) zero_lt_one
        (fun _ _ _ => weight) valid localModel
    exact ⟨core, rep, copies, rank, fun v hv i σ => stable v hv i σ (cover σ),
      shape, model⟩

end Q484.ExtensionsFull
