import Q484.Compression.FullStationDefs
import Q484.Smooth.FlattenDigits
import Q484.Smooth.Kernel

namespace Q484.Unnumbered20
open Q484.Smooth Q484.Compression

theorem earlyN5DigitColumn25 {m s N k : ℕ} [NeZero N]
    (x : ℝ) (t : Fin (m*s) × Bool) (base r : ℕ) (digits : ℕ → Fin k → ℤ)
    (he : ∀ a ∈ Finset.range (2*⌊x^3/2⌋₊+1),
      (2 : ℤ)^r * kernelFreq ⌊x^3/2⌋₊ a =
        ∑ j, ∏ l, digitFactor base (digits a j) j l)
    (w : ℕ → ℂ) (i y : Fin m → Fin N) :
    (fullTranslation N x t w (fun a => (2 : ℤ)^r * kernelFreq ⌊x^3/2⌋₊ a) *
      tensorWave (Fin m) N) i y =
    (∑ a ∈ Finset.range (2*⌊x^3/2⌋₊+1), w a *
      bitCharacter (∑ j, ∏ l, digitFactor base (digits a j) j l)
        ((y (gridActive t)).val / (N : ℝ))) * tensorWave (Fin m) N i y := by
  classical
  rw [fullTranslation, Matrix.sum_mul, Matrix.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro a ha
  rw [he a ha, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  congr 1
  simp only [Matrix.mul_apply, tensorCyclicShift, Matrix.of_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [tensorWave_apply, waveMatrix, Matrix.of_apply, cyclicWave_translate,
    Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single (gridActive t)]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj, bitCharacter]
  · simp

end Q484.Unnumbered20
