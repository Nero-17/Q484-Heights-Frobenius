import Q484.HeightGrid.MarkSum
import Q484.HeightGrid.SeriesCut
import Q484.Tensor.LocalPath

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Tensor MvPolynomial NumberField
open scoped Classical

theorem n17DenArrayLocalPair {I J F K A : Type} [Field F] [NumberField F]
    [NormedField K] [CompleteSpace K] {T U : A → Type} (s : Finset A)
    (P : ∀ a, MarkSeries I J F (T a)) (Q : ∀ a, MarkSeries I J F (U a))
    (c : I → F) (base N factor D J₁ : ℕ)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (σ : F →+* K) (x : MarkParam I J → K)
    (recvHeight C₁ prec : ℝ) (hv : 0 ≤ recvHeight) (hprec : 0 ≤ prec)
    (a : F) (p : MvPolynomial (MarkParam I J) F) (unit : ‖σ a‖ ≤ 1) :
    let A₁ := ⌈C₁ * prec⌉₊
    let W := MarkSeries.sum s (fun i => (P i).multiply (Q i))
    let δ := (2 : ℝ)^(-40 * prec) / (2 : ℝ)^recvHeight
    σ a = (∑' n, eval x (MvPolynomial.map σ (W.layer c n))) →
    p = jetCut (W.layer c) A₁ →
    (clearsGrid (jetDenominator base N factor A₁ D J₁) (jetCut (W.layer c) A₁) ∧
      (2 : ℝ)^recvHeight * ‖(∑' n, eval x (MvPolynomial.map σ (W.layer c n))) -
        eval x (MvPolynomial.map σ (jetCut (W.layer c) A₁))‖ ≤ (2 : ℝ)^(-40 * prec)) →
    clearsGrid (jetDenominator base N factor A₁ D J₁) p ∧
      0 ≤ δ ∧ (2 : ℝ)^recvHeight * δ ≤ (2 : ℝ)^(-40 * prec) ∧
      localPair 1 δ (σ a) (eval x (MvPolynomial.map σ p)) := by
  intro A₁ W δ ha hp h
  rw [← ha, ← hp] at h
  have hpos : 0 < (2 : ℝ)^recvHeight := by positivity
  have herr : ‖σ a - eval x (MvPolynomial.map σ p)‖ ≤ δ := by
    exact (le_div_iff₀ hpos).mpr ((mul_comm _ _).trans_le h.2)
  have hδ : δ ≤ 1 := by
    unfold δ
    rw [div_le_iff₀ hpos, one_mul]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
  refine ⟨h.1, by unfold δ; positivity, ?_, unit, ?_, herr⟩
  · unfold δ
    rw [mul_comm, div_mul_cancel₀ _ hpos.ne']
  · have ht := ultra (eval x (MvPolynomial.map σ p) - σ a) (σ a)
    rw [sub_add_cancel, norm_sub_rev] at ht
    exact ht.trans (max_le (herr.trans hδ) unit)

end Q484.HeightGrid
