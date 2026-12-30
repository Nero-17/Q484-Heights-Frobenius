import Mathlib.RingTheory.Ideal.Quotient.PowTransition

theorem Q484.n22ReductionKernel (R : Type*) [CommRing R]
    (I m : Ideal R) (h : I ≤ m) (e : ℕ) (he : m ^ e ≤ I) :
    Function.Surjective (Ideal.Quotient.factor h) ∧
      (RingHom.ker (Ideal.Quotient.factor h)) ^ e = ⊥ := by
  refine ⟨Ideal.Quotient.factor_surjective h, ?_⟩
  rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow]
  apply bot_unique
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  change Ideal.Quotient.mk I x ∈ (⊥ : Ideal (R ⧸ I))
  exact Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (he hx))
