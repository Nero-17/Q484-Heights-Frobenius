import Q484.Quant.UniformJoint
import Q484.Quant.PaperPrecision

namespace Q484.Quant
open Filter Q484.Main Q484.Readout Q484.Stopping Q484.Criterion Q484.Tensor MvPolynomial
set_option maxHeartbeats 2500000

theorem n15BinaryUniformJointPrecision :
open Q484.Quant Filter Q484.Main Q484.Readout Q484.Stopping Q484.Criterion Q484.Tensor MvPolynomial in
∀ {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] {r u : ℕ} {E : ℝ} {z : ι → K} (x : QuantitativeInput r u E z)
    (b D : ℕ) (hb : 1 ≤ b) (hd : 1 ≤ D) (hr : 0 < r)
    {a A β L : ℝ} (ha : 0 < a) (hA : 1 ≤ A) (hβ : 0 < β) (hβ' : β < 1) (hl : 0 < L)
    {τ : ℂ} (hτ : τ ≠ 0) (U : Matrix ι ι ℂ) (hu : IsUnit U.det) (v : ι → ℂ),
    ∃ C : ℝ, 0 < C ∧ ScaleBound b u C ∧ ∀ᶠ n in atTop, ∀ j ∈ Finset.range u,
      let M := powerLevel C (x.powerStage A n (u - 1)) j
      let N := naturalLevel C (x.powerStage A n (u - 1)) j
      let y := x.powerStage A n j
      let D₂ := y ^ ((⌊Real.log 2 * y ^ β / Real.log y⌋₊ : ℝ) / L)
      ∀ (m : ℕ) (Λ : ℝ) (W : Submodule ℂ (PowerSpace ι (Fintype.card ι * r))),
      M ≤ (m : ℝ) → (m : ℝ) ≤ 2 * M →
      0 < Λ → x.powerStage A n j ≤ Real.log Λ → Real.log Λ ≤ 3 * x.powerStage A n j →
      (∀ w : ι → ℂ, ∀ y ∈ W, tensorShear (Fintype.card ι * r) w y ∈ W) →
      Metric.infDist (sample (Fintype.card ι * r) τ U v)
        (W : Set _) ≤ ((2:ℝ)^(N^5))⁻¹ →
        1 < y →
        40 * Q484.Scales.precision ((1+x.θ/2)*a/2) m ⌈D₂⌉₊ ≤
          30 * ((m : ℝ) * D₂ ^ ((1+x.θ)*a)) →
        coeffHeight (x.f n) ≤ (m : ℝ) ∧
        Λ ^ (2*b) ≤ (m : ℝ) ^ ((1:ℝ)/20) ∧
        2 ≤ Module.finrank ℂ W ∧
        (∀ w : Fin (Fintype.card ι * r) → Letter ι,
          localPair 1 ((2:ℝ) ^ (-40 * Q484.Scales.precision ((a+x.θ*a/2)/2) m ⌈D₂⌉₊))
            (pureCoordinates _ (jetDirection ι K) w)
            (aeval z (jetTensor _ (fun i => (x.a n i : ℚ)) (jetDirection ι ℚ)
              (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)) w))) ∧
        ∀ t : ℕ, 0 < t → t ≤ m^D →
        ∀ T : TraceData (aeval z (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n))) W (x.form n)
          (fun _ : Option (ι → Fin t) => 1)
          (fun i => aeval (gridPoint (x.a n) i) (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)))
          (gridJet (Fintype.card ι * r) τ U (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)) (x.a n))
          none ((2:ℝ)^(m^4))⁻¹, ¬ TraceCongruences T := by
  intro ι K _ _ _ _ _ r u E z x b D hb hd hr a A β L ha hA hβ hβ' hl τ hτ U hu v
  obtain ⟨C,hC,hscale,hgrid⟩ := x.uniform_joint_grid b D hb hd hr ha hA hβ hβ' hl hτ U hu v
  refine ⟨C,hC,hscale,?_⟩
  filter_upwards [hgrid] with n hn
  intro j hj M N y D₂ m Λ W hlo hhi hΛ h1 h2 hs hc hy hprec
  obtain ⟨hh,hsize,hrank,hjet,htrace⟩ := hn j hj m Λ W hlo hhi hΛ h1 h2 hs hc
  refine ⟨hh,hsize,hrank,?_,htrace⟩
  intro w
  refine ⟨(hjet w).1,(hjet w).2.1,(hjet w).2.2.trans ?_⟩
  have hy0 := zero_lt_one.trans hy
  have hc2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hcount : ⌊Real.log 2 * y ^ β / Real.log y⌋₊ ≤ groupCount β y := by
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (Real.rpow_pos_of_pos hy0 β).le hc2) (Real.log_pos hy).le
  have hD : D₂ ≤ stageD β L y :=
    Real.rpow_le_rpow_of_exponent_le hy.le
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount) hl.le)
  have hp := Real.rpow_le_rpow (show 0 ≤ D₂ from
    (Real.rpow_pos_of_pos hy0 _).le) hD (mul_pos (add_pos zero_lt_one x.ht) ha).le
  have hmul := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) m)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  rw [show (a+x.θ*a/2)/2 = (1+x.θ/2)*a/2 by ring, neg_mul, neg_mul]
  exact neg_le_neg (hprec.trans (mul_le_mul_of_nonneg_left hmul (by norm_num)))

end Q484.Quant
