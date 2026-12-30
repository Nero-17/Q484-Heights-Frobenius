import Q484.Compression.GridDiagonal

namespace Q484.Compression
open Q484.Smooth

theorem earlyN5GridScale25 (N s m : ℕ) [NeZero N] (R : ℝ) (hR : 1 ≤ R)
    (t : Fin (m*s) × Bool) :
    let x := R ^ (1/3 : ℝ)
    let r := ((finProdFinEquiv (m := m) (n := s)).symm t.1).2.val
    0 < x ∧ x^3 = R ∧ 1/x = R ^ (-1/3 : ℝ) ∧ r < s ∧
      ∀ z : Fin N, gridFactor N s m x t (gridActive t) z =
        (correctedHalf centeredLength (cosineDensity ⌊R/2⌋₊) (R ^ (-1/3 : ℝ)) t.2
          ((2 : ℝ)^r * (z.val / (N : ℝ))) : ℂ) := by
  intro x r
  have hp : 0 < R := zero_lt_one.trans_le hR
  have hc : x^3 = R := by
    unfold x
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  have he : 1/x = R ^ (-1/3 : ℝ) := by
    rw [neg_div, Real.rpow_neg hp.le, one_div]
  refine ⟨Real.rpow_pos_of_pos hp _, hc, he,
    ((finProdFinEquiv (m := m) (n := s)).symm t.1).2.isLt, ?_⟩
  intro z
  simp only [gridFactor, if_true, ↓reduceIte, hc, he, r]

end Q484.Compression
