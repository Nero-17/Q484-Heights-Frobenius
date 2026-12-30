import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.Prime.Lemmas

open NumberField IsDedekindDomain
open scoped NumberField

namespace Q484.Local

theorem u8RatPrime : ∀ (p : ℕ) [hp : Fact p.Prime] (w : NumberField.FinitePlace ℚ), w (p : ℚ) < 1 → w (p : ℚ) = (1 : ℝ) / (p : ℝ) := by
  intro p hp w hw
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hpO : Prime (p : 𝓞 ℚ) := by
    apply (MulEquiv.prime_iff Rat.ringOfIntegersEquiv).mp
    rw [map_natCast]
    exact Nat.prime_iff_prime_int.mp hp.out
  have hm : (Ideal.span {(p : 𝓞 ℚ)}).IsMaximal := by
    apply Ring.DimensionLEOne.maximalOfPrime
    · exact mt Submodule.span_singleton_eq_bot.mp hpO.ne_zero
    · exact (Ideal.span_singleton_prime hpO.ne_zero).mpr hpO
  have hid (u : FinitePlace ℚ) (hu : u (p : ℚ) ≠ 1) :
      Ideal.span {(p : 𝓞 ℚ)} = u.maximalIdeal.asIdeal := by
    apply hm.eq_of_le (HeightOneSpectrum.isMaximal u.maximalIdeal).ne_top
    apply (Ideal.span_singleton_le_iff_mem u.maximalIdeal.asIdeal).mpr
    by_contra h
    have he := (FinitePlace.norm_eq_one_iff_notMem ℚ u.maximalIdeal (p : 𝓞 ℚ)).mpr h
    rw [map_natCast, FinitePlace.norm_embedding_eq] at he
    exact hu he
  have hsingle : ∀ u : FinitePlace ℚ, u ≠ w → u (p : ℚ) = 1 := by
    intro u hne
    by_contra hu
    exact hne ((FinitePlace.maximalIdeal_inj u w).mp
      (HeightOneSpectrum.ext_iff.mpr ((hid u hu).symm.trans (hid w hw.ne))))
  have hprod := FinitePlace.prod_eq_inv_abs_norm hpQ
  rw [finprod_eq_single (fun u : FinitePlace ℚ => u (p : ℚ)) w hsingle] at hprod
  simpa [Algebra.norm_self, one_div] using hprod

end Q484.Local
