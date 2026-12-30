import Q484.HeightGrid.SeriesBudget
import Q484.JointCrystal.Entry75JinAtomicLocal

namespace Q484.HeightGrid
open Q484.Tensor Q484.Crystal Q484.Readout MvPolynomial
variable {I J F K T : Type} [Field F] [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

theorem entry75JinAtomicRecvBudget (S : MarkSeries I J F T) (c : I → F)
    (σ : F →+* K) (x : MarkParam I J → K)
    {gain P m recvHeight : ℝ} (hg : 0 < gain) (hP : 0 ≤ P)
    (hv : 0 ≤ recvHeight) (hm : m + recvHeight ≤ P)
    (R : MarkParam I J → ℝ) (pos : ∀ j, 0 ≤ R j)
    (hx : ∀ j, ‖x (.inl j)‖ ≤ R (.inl j) * (2 : ℝ)^(-gain))
    (hc : ∀ i, ‖σ (c i)‖ ≤ R (.inr i) * (2 : ℝ)^(-gain))
    (hj : ∀ n, ∀ b ∈ S.terms n, ‖eval x (MvPolynomial.map σ (S.jet n b))‖ *
      ∏ j, R (S.index n b j) ≤ (2 : ℝ)^m)
    (a : F) (p : MvPolynomial (MarkParam I J) F)
    (ha : σ a = ∑' n, eval x (MvPolynomial.map σ (S.layer c n)))
    (hp : p = jetCut (S.layer c) (seriesCutOrder gain P))
    (unit : ‖σ a‖ ≤ 1) :
    let δ := (2 : ℝ)^(-40 * P) / (2 : ℝ)^recvHeight
    0 ≤ δ ∧ (2 : ℝ)^recvHeight * δ ≤ (2 : ℝ)^(-40 * P) ∧
      localPair 1 δ (σ a) (eval x (MvPolynomial.map σ p)) := by
  dsimp only
  have hvpos : 0 < (2 : ℝ)^recvHeight := by positivity
  refine ⟨by positivity, ?_, ?_⟩
  · rw [mul_comm, div_mul_cancel₀ _ hvpos.ne']
  refine entry75JinAtomicLocal S c (seriesCutOrder gain P) σ x ((2 : ℝ)^m)
    ((2 : ℝ)^(-gain)) _ (by positivity) (by positivity) (gainRatio_lt_one hg)
    R pos hx hc hj a p ha hp (Or.inr unit) ?_
  have ht := seriesCutBudget (r := (2 : ℝ)^(-gain)) hg hP hm (by positivity) le_rfl
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2) m recvHeight, mul_right_comm] at ht
  have htail := (le_div_iff₀ hvpos).mpr ht
  refine le_min htail (htail.trans ?_)
  rw [div_le_iff₀ hvpos, one_mul]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)

end Q484.HeightGrid
