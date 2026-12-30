import Q484.ExtensionsFull.Representatives

namespace Q484.ExtensionsFull
open Q484.Criterion

theorem n4TotallyComplexReps : ∀ {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyComplex F] (threshold : ℝ), threshold ≤ 1 → ∃ S : Finset (F →ₐ[ℚ] ℂ), (∀ σ ∈ S, Q484.Criterion.conjEmbedding σ ∉ S) ∧ (∀ σ : F →ₐ[ℚ] ℂ, Q484.ExtensionsFull.represented S σ) ∧ 2 * S.card = Module.finrank ℚ F ∧ threshold * (Module.finrank ℚ F : ℝ) ≤ 2 * (S.card : ℝ) := by
  classical
  intro F _ _ _ threshold ht
  let e := Fintype.equivFin (F →ₐ[ℚ] ℂ)
  let S := Finset.univ.filter fun σ => e σ < e (conjEmbedding σ)
  have mem (σ : F →ₐ[ℚ] ℂ) : σ ∈ S ↔ e σ < e (conjEmbedding σ) :=
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ σ))
  have sep : ∀ σ ∈ S, conjEmbedding σ ∉ S := by
    intro σ hσ hc
    have h := (mem _).mp hc
    rw [conjEmbedding_twice] at h
    exact (not_lt_of_ge (le_of_lt ((mem σ).mp hσ))) h
  have allmem : ∀ σ : F →ₐ[ℚ] ℂ, represented S σ := by
    intro σ
    have hn : e (conjEmbedding σ) ≠ e σ := by
      intro eq
      apply NumberField.IsTotallyComplex.complexEmbedding_not_isReal σ.toRingHom
      apply RingHom.ext
      intro x
      exact DFunLike.congr_fun (e.injective eq) x
    rcases lt_or_gt_of_ne hn with h | h
    · right
      exact (mem _).mpr (by rw [conjEmbedding_twice]; exact h)
    · exact Or.inl ((mem _).mpr h)
  have card : 2 * S.card = Module.finrank ℚ F := by
    have hu : Finset.univ.filter (represented S) = Finset.univ := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, allmem σ, and_self]
    rw [← represented_card S sep, hu, Finset.card_univ, AlgHom.card]
  refine ⟨S, sep, allmem, card, ?_⟩
  have hc : (2 : ℝ) * (S.card : ℝ) = (Module.finrank ℚ F : ℝ) := by exact_mod_cast card
  rw [hc]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) ht

end Q484.ExtensionsFull
