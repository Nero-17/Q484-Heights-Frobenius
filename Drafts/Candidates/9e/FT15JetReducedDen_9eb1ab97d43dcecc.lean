import Q484.Readout.JetTensor
import Q484.Readout.JetSample
import Mathlib.Data.Rat.Lemmas

namespace Q484.Readout

theorem ft15JetReducedDen {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (a : ι → ℤ) (f : MvPolynomial ι ℤ)
    (ha : MvPolynomial.eval a f ≠ 0) :
    let H := jetTensor k (fun i => (a i : ℚ)) (jetDirection ι ℚ)
      (MvPolynomial.map (Int.castRingHom ℚ) f)
    (∀ w m, ∃ b : ℤ, (MvPolynomial.eval a f : ℚ) * (H w).coeff m = (b : ℚ)) →
    0 < (MvPolynomial.eval a f).natAbs ∧
      ∀ w m, (∃ b : ℤ, ((MvPolynomial.eval a f).natAbs : ℚ) * (H w).coeff m = (b : ℚ)) ∧
        ((H w).coeff m).den ∣ (MvPolynomial.eval a f).natAbs := by
  intro H clear
  refine ⟨Int.natAbs_pos.mpr ha, ?_⟩
  intro w m
  obtain ⟨b, hb⟩ := clear w m
  constructor
  · rcases le_total 0 (MvPolynomial.eval a f) with h | h
    · refine ⟨b, ?_⟩
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg h, hb]
    · refine ⟨-b, ?_⟩
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonpos h, Int.cast_neg,
        neg_mul, hb, Int.cast_neg]
  · have hn : (MvPolynomial.eval a f : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
    have hq : (H w).coeff m = (b : ℚ) / (MvPolynomial.eval a f : ℚ) :=
      (eq_div_iff hn).mpr (by rw [mul_comm]; exact hb)
    rw [hq, Rat.intCast_div_eq_divInt]
    obtain ⟨z, hz⟩ := Rat.den_dvd b (MvPolynomial.eval a f)
    exact ⟨z.natAbs, by simpa only [Int.natAbs_mul, Int.natAbs_natCast] using
      congrArg Int.natAbs hz⟩

end Q484.Readout
