import Q484.HeightGrid.MarkSum
import Q484.HeightGrid.SeriesCut
import Q484.Local.Monomial

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout MvPolynomial NumberField
open scoped Classical

theorem n17DenArrayRecvTail {I J F K A : Type} [Field F] [NumberField F]
    [NormedField K] [CompleteSpace K] {T U : A → Type} (s : Finset A)
    (P : ∀ a, MarkSeries I J F (T a)) (Q : ∀ a, MarkSeries I J F (U a))
    (c : I → F) (base N factor D J₁ : ℕ)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (σ : F →+* K) (x : MarkParam I J → K)
    (R : MarkParam I J → ℝ) (pos : ∀ j, 0 ≤ R j)
    (ratio gain gaussBits extractionBits recvHeight C₁ prec : ℝ)
    (hr : 0 ≤ ratio) (hr' : ratio < 1) (hg : 0 < gain)
    (hsmall : ratio ≤ (2 : ℝ)^(-gain)) (hprec : 0 ≤ prec)
    (hcost : gaussBits + extractionBits + recvHeight ≤ prec) (hscale : 41 ≤ gain * C₁)
    (hx : ∀ j, ‖x (.inl j)‖ ≤ R (.inl j) * ratio)
    (hc : ∀ i, ‖σ (c i)‖ ≤ R (.inr i) * ratio)
    (left right : A → ℝ)
    (hp : ∀ a ∈ s, ∀ n, ∀ b ∈ (P a).terms n,
      ‖eval x (MvPolynomial.map σ ((P a).jet n b))‖ *
        ∏ j, R ((P a).index n b j) ≤ left a)
    (hq : ∀ a ∈ s, ∀ n, ∀ b ∈ (Q a).terms n,
      ‖eval x (MvPolynomial.map σ ((Q a).jet n b))‖ *
        ∏ j, R ((Q a).index n b j) ≤ right a)
    (hprod : ∀ a ∈ s, left a * right a ≤ (2 : ℝ)^(gaussBits + extractionBits)) :
    let A₁ := ⌈C₁ * prec⌉₊
    let W := MarkSeries.sum s (fun a => (P a).multiply (Q a))
    W.layerIntegral c base N factor A₁ D J₁ →
      clearsGrid (jetDenominator base N factor A₁ D J₁) (jetCut (W.layer c) A₁) ∧
      (2 : ℝ)^recvHeight * ‖(∑' n, eval x (MvPolynomial.map σ (W.layer c n))) -
        eval x (MvPolynomial.map σ (jetCut (W.layer c) A₁))‖ ≤ (2 : ℝ)^(-40 * prec) := by
  intro A₁ W hint
  refine ⟨hint.toIntegral.clear, ?_⟩
  let φ := (eval x).comp (MvPolynomial.map σ)
  have hgauss : ∀ n, ∀ b ∈ W.terms n,
      ‖eval x (MvPolynomial.map σ (W.jet n b))‖ *
        ∏ j, R (W.index n b j) ≤ (2 : ℝ)^(gaussBits + extractionBits) := by
    intro n
    refine MarkSeries.sum_gauss s (fun a => (P a).multiply (Q a)) φ R (h := n) ?_
    intro a ha b hb
    exact ((P a).multiply_gauss (Q a) φ R pos (hp a ha) (hq a ha) n b hb).trans
      (hprod a ha)
  have tail := (W.trunc_error c A₁ ultra σ x ((2 : ℝ)^(gaussBits + extractionBits))
    ratio (by positivity) hr hr' R pos hx hc hgauss).1
  refine (mul_le_mul_of_nonneg_left tail
    (by positivity : 0 ≤ (2 : ℝ)^recvHeight)).trans ?_
  rw [← mul_assoc, mul_comm ((2 : ℝ)^recvHeight) ((2 : ℝ)^(gaussBits + extractionBits)),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  simpa only [div_one, A₁] using
    (Q484.Local.taylorPrecision (δ := 1) hr one_pos
      (le_refl ((2 : ℝ)^(gaussBits + extractionBits + recvHeight)))
      (by simpa only [div_one] using hsmall : ratio / 1 ≤ (2 : ℝ)^(-gain))
      (Q484.Local.taylorOrderBudget hprec hg hcost hscale))

end Q484.HeightGrid
