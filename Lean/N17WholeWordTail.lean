import Q484.HeightGrid.SeriesCut
import Q484.Local.Monomial

namespace Q484.HeightGrid
open Q484.Crystal Q484.Readout MvPolynomial

theorem n17WholeWordTail {I J F K T W : Type} [Field F] [NormedField K] [CompleteSpace K]
    (S : W → MarkSeries I J F T) (c : I → F)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (σ : F →+* K) (x : MarkParam I J → K)
    (R : MarkParam I J → ℝ) (pos : ∀ j, 0 ≤ R j)
    (ratio gain gaussBits extractionBits C₁ P : ℝ)
    (hr : 0 ≤ ratio) (hr' : ratio < 1) (hg : 0 < gain)
    (hsmall : ratio ≤ (2 : ℝ)^(-gain)) (hP : 0 ≤ P)
    (hcost : gaussBits + extractionBits ≤ P) (hscale : 41 ≤ gain * C₁)
    (hx : ∀ j, ‖x (.inl j)‖ ≤ R (.inl j) * ratio)
    (hc : ∀ i, ‖σ (c i)‖ ≤ R (.inr i) * ratio)
    (hj : ∀ w n, ∀ b ∈ (S w).terms n,
      ‖eval x (MvPolynomial.map σ ((S w).jet n b))‖ *
        ∏ j, R ((S w).index n b j) ≤ (2 : ℝ)^gaussBits * (2 : ℝ)^extractionBits) :
    ∀ w, ‖(∑' n, eval x (MvPolynomial.map σ ((S w).layer c n))) -
      eval x (MvPolynomial.map σ (jetCut ((S w).layer c) ⌈C₁ * P⌉₊))‖ ≤
        (2 : ℝ)^(-40 * P) := by
  intro w
  have bound : (2 : ℝ)^gaussBits * (2 : ℝ)^extractionBits ≤
      (2 : ℝ)^(gaussBits + extractionBits) :=
    (Real.rpow_add (by norm_num : (0 : ℝ) < 2) gaussBits extractionBits).symm.le
  refine ((S w).trunc_error c ⌈C₁ * P⌉₊ ultra σ x
    ((2 : ℝ)^gaussBits * (2 : ℝ)^extractionBits) ratio
    (by positivity) hr hr' R pos hx hc (hj w)).1.trans ?_
  simpa only [div_one] using
    (Q484.Local.taylorPrecision (δ := 1) hr one_pos bound
      (by simpa only [div_one] using hsmall : ratio / 1 ≤ (2 : ℝ)^(-gain))
      (Q484.Local.taylorOrderBudget hP hg hcost hscale))

end Q484.HeightGrid
