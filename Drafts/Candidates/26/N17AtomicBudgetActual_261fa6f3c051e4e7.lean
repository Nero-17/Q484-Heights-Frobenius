import Q484.HeightGrid.SeriesBudget
import Q484.JointCrystal.Entry75JinAtomicLocal

namespace Q484.HeightGrid
open Q484.Tensor Q484.Crystal Q484.Readout MvPolynomial
variable {I J F K T : Type} [Field F] [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

theorem entry75JinAtomicBudgetActual (S : MarkSeries I J F T) (c : I → F)
    (σ : F →+* K) (x : MarkParam I J → K)
    {gain P m : ℝ} (hg : 0 < gain) (hP : 0 ≤ P) (hm : m ≤ P)
    (R : MarkParam I J → ℝ) (pos : ∀ j, 0 ≤ R j)
    (hx : ∀ j, ‖x (.inl j)‖ ≤ R (.inl j) * (2 : ℝ)^(-gain))
    (hc : ∀ i, ‖σ (c i)‖ ≤ R (.inr i) * (2 : ℝ)^(-gain))
    (hj : ∀ n, ∀ b ∈ S.terms n, ‖eval x (MvPolynomial.map σ (S.jet n b))‖ *
      ∏ j, R (S.index n b j) ≤ (2 : ℝ)^m)
    (a : F) (p : MvPolynomial (MarkParam I J) F)
    (ha : σ a = ∑' n, eval x (MvPolynomial.map σ (S.layer c n)))
    (hp : p = jetCut (S.layer c) (seriesCutOrder gain P))
    (unit : ‖σ a‖ ≤ 1) :
    localPair 1 ((2 : ℝ)^(-40 * P)) (σ a) (eval x (MvPolynomial.map σ p)) := by
  refine entry75JinAtomicLocal S c (seriesCutOrder gain P) σ x ((2 : ℝ)^m)
    ((2 : ℝ)^(-gain)) _ (by positivity) (by positivity) (gainRatio_lt_one hg)
    R pos hx hc hj a p ha hp (Or.inr unit) ?_
  have ht := seriesCutBudget (r := (2 : ℝ)^(-gain)) hg hP hm (by positivity) le_rfl
  refine le_min ht (ht.trans ?_)
  simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (show -40 * P ≤ 0 by linarith)

end Q484.HeightGrid
