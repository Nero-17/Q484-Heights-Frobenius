import Mathlib

open NumberField
open scoped Classical
namespace Q484.OnePlaceFull

theorem ft11ActualWeight
    (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (i : F) (hi : i ^ 2 = -1) (σ : F →+* ℂ) :
    letI : Algebra F ℂ := σ.toAlgebra
    let S := Finset.univ.image (fun ρ : K →ₐ[F] ℂ => InfinitePlace.mk ρ.toRingHom)
    S.card = Module.finrank F K ∧
      (∑ w ∈ S, (w.mult : ℝ) / (Module.finrank ℚ K : ℝ)) =
        2 / (Module.finrank ℚ F : ℝ) := by
  let : Algebra F ℂ := σ.toAlgebra
  let S := Finset.univ.image (fun ρ : K →ₐ[F] ℂ => InfinitePlace.mk ρ.toRingHom)
  have nonreal : ¬ ComplexEmbedding.IsReal σ := by
    intro h
    have hstar : star (σ i) = σ i :=
      DFunLike.congr_fun (ComplexEmbedding.isReal_iff.mp h) i
    have him := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at him
    have hs : (σ i) ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
    have hr := congrArg Complex.re hs
    simp only [pow_two, Complex.mul_re, Complex.neg_re, Complex.one_re] at hr
    have hz : (σ i).im = 0 := by linarith
    rw [hz] at hr
    nlinarith [sq_nonneg (σ i).re]
  have restrict_eq (ρ : K →ₐ[F] ℂ) : ρ.toRingHom.comp (algebraMap F K) = σ := by
    exact RingHom.ext fun x => ρ.commutes x
  have sep (ρ τ : K →ₐ[F] ℂ) : ComplexEmbedding.conjugate ρ.toRingHom ≠ τ.toRingHom := by
    intro h
    let ψ : ComplexEmbedding.Extension K σ := ⟨ρ.toRingHom, ⟨restrict_eq ρ⟩⟩
    apply ComplexEmbedding.Extension.conjugate_comp_ne ψ nonreal
    change (ComplexEmbedding.conjugate ρ.toRingHom).comp (algebraMap F K) = σ
    rw [h, restrict_eq τ]
  have hinj : Function.Injective (fun ρ : K →ₐ[F] ℂ => InfinitePlace.mk ρ.toRingHom) := by
    intro ρ τ h
    rcases InfinitePlace.mk_eq_iff.mp h with he | he
    · exact AlgHom.toRingHom_injective he
    · exact (sep ρ τ he).elim
  have hc : S.card = Module.finrank F K := by
    unfold S
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, AlgHom.card F K ℂ]
  refine ⟨hc, ?_⟩
  change (∑ w ∈ S, (w.mult : ℝ) / (Module.finrank ℚ K : ℝ)) = _
  have hm (w : InfinitePlace K) (hw : w ∈ S) : w.mult = 2 := by
    obtain ⟨ρ, _, rfl⟩ := Finset.mem_image.mp hw
    apply InfinitePlace.IsComplex.mult_eq_two
    exact InfinitePlace.isComplex_mk_iff.mpr (fun h => sep ρ ρ (ComplexEmbedding.isReal_iff.mp h))
  have hwgt : ∀ w ∈ S, (w.mult : ℝ) / (Module.finrank ℚ K : ℝ) =
      ((2 : ℕ) : ℝ) / (Module.finrank ℚ K : ℝ) := by
    intro w hw
    rw [hm w hw]
  rw [Finset.sum_congr rfl hwgt]
  rw [Finset.sum_const, nsmul_eq_mul, hc, ← Module.finrank_mul_finrank ℚ F K, Nat.cast_mul]
  have hF : (Module.finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have hK : (Module.finrank F K : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := F) (M := K)).ne'
  norm_num
  field_simp

end Q484.OnePlaceFull
