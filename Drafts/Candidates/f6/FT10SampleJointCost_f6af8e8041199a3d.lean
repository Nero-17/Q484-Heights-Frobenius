import Q484.Local.MaximalDen
import Q484.Smooth.Principal
import Q484.JointCrystal.ManyPairAtlasReplDen

namespace Q484.Quant
open Q484.Smooth Q484.Local Q484.JointCrystal NumberField
open scoped NumberField

theorem ft10SampleJointCost {F U V : Type} [Field F] [NumberField F]
    (X : U × V → F) (I : Ideal (𝓞 F)) (hI : I = maximalDen X) (hne : I ≠ ⊥)
    (c₀ d k T p m : ℕ) (B H : ℝ) (hc : 0 < c₀) (hd : d = c₀ ^ k)
    (hlog : Real.log (c₀ : ℝ) ≤ B * Real.log (m : ℝ))
    (hprice : normalizedLogNorm I / Real.log 2 ≤ H) :
    normalizedLogNorm ((Ideal.span {(d : 𝓞 F)}) ^ T * maximalDen X ^ p) / Real.log 2 =
      (T : ℝ) * Real.log (d : ℝ) / Real.log 2 + (p : ℝ) * (normalizedLogNorm I / Real.log 2) ∧
    normalizedLogNorm ((Ideal.span {(d : 𝓞 F)}) ^ T * maximalDen X ^ p) / Real.log 2 ≤
      (T : ℝ) * ((k : ℝ) * (B * Real.log (m : ℝ))) / Real.log 2 + (p : ℝ) * H := by
  have hpos : 0 < d := by rw [hd]; exact pow_pos hc k
  have hspan : (Ideal.span {(d : 𝓞 F)} : Ideal (𝓞 F)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have hpow (J : Ideal (𝓞 F)) (n : ℕ) :
      normalizedLogNorm (J ^ n) = (n : ℝ) * normalizedLogNorm J := by
    unfold normalizedLogNorm
    rw [map_pow, Nat.cast_pow, Real.log_pow, mul_div_assoc]
  have hD : (Ideal.span {(d : 𝓞 F)}) ^ T ≠ ⊥ := pow_ne_zero T hspan
  have hIp : I ^ p ≠ ⊥ := pow_ne_zero p hne
  rw [← hI, manyPairAtlasMulNorm hD hIp, hpow, hpow I, normalizedLogNorm_natCast,
    add_div, mul_div_assoc (p : ℝ)]
  refine ⟨rfl, add_le_add ?_ (mul_le_mul_of_nonneg_left hprice (Nat.cast_nonneg _))⟩
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg T)
  rw [hd, Nat.cast_pow, Real.log_pow]
  exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)

end Q484.Quant
