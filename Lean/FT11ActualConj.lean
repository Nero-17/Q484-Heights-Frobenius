import Mathlib

open NumberField
namespace Q484.OnePlaceFull

theorem ft11ActualConj
    (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (i : F) (hi : i ^ 2 = -1) (σ : F →ₐ[ℚ] ℂ) :
    (∀ ρ : K →ₐ[ℚ] ℂ, (∀ x : F, ρ (algebraMap F K x) = σ x) →
      ∃ x ∈ Set.range (algebraMap F K), star (ρ x) ≠ ρ x) ∧
    (∀ ρ τ : K →ₐ[ℚ] ℂ, (∀ x : F, ρ (algebraMap F K x) = σ x) →
      (∀ x : F, τ (algebraMap F K x) = σ x) →
      ComplexEmbedding.conjugate ρ.toRingHom ≠ τ.toRingHom) ∧
    Set.InjOn (fun ρ : K →ₐ[ℚ] ℂ => InfinitePlace.mk ρ.toRingHom)
      {ρ | ∀ x : F, ρ (algebraMap F K x) = σ x} := by
  have nonreal : star (σ i) ≠ σ i := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at him
    have hs : (σ i) ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
    have hr := congrArg Complex.re hs
    simp only [pow_two, Complex.mul_re, Complex.neg_re, Complex.one_re] at hr
    have hz : (σ i).im = 0 := by linarith
    rw [hz] at hr
    nlinarith [sq_nonneg (σ i).re]
  have sep : ∀ ρ τ : K →ₐ[ℚ] ℂ, (∀ x : F, ρ (algebraMap F K x) = σ x) →
      (∀ x : F, τ (algebraMap F K x) = σ x) →
      ComplexEmbedding.conjugate ρ.toRingHom ≠ τ.toRingHom := by
    intro ρ τ hρ hτ heq
    have h := DFunLike.congr_fun heq (algebraMap F K i)
    change star (ρ (algebraMap F K i)) = τ (algebraMap F K i) at h
    rw [hρ, hτ] at h
    exact nonreal h
  refine ⟨?_, sep, ?_⟩
  · intro ρ hρ
    refine ⟨algebraMap F K i, ⟨i, rfl⟩, ?_⟩
    rw [hρ]
    exact nonreal
  · intro ρ hρ τ hτ heq
    rcases InfinitePlace.mk_eq_iff.mp heq with h | h
    · exact AlgHom.ext fun x => DFunLike.congr_fun h x
    · exact (sep ρ τ hρ hτ h).elim

end Q484.OnePlaceFull
