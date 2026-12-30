import N15BinaryLayerLimits
import N15BinaryMovingPaper
import N15BinaryPowerLevelBound
import Q484.Quant.LayerParameters
import Q484.Quant.PaperPrecision
open Q484.Quant Q484.Main Q484.Scales MvPolynomial Filter Topology

theorem Q484.Quant.n15BinaryGridScales :
open Q484.Quant Q484.Main Q484.Scales MvPolynomial Filter Topology in
∀ {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] {d u : ℕ} {E : ℝ} {z : ι → K}
    (x : QuantitativeInput d u E z) (small : x.SmallValue)
    (hd : 0 < d) {a A : ℝ} (ha : 0 < a) (hA : 1 ≤ A)
    {b : ℕ} {C : ℝ} (hb : 1 ≤ b) (hscale : ScaleBound b u C)
    {j m : ℕ → ℕ} (hs : ∀ᶠ n in atTop, j n < u ∧
      powerLevel C (x.powerStage A n (u-1)) (j n) ≤ (m n : ℝ) ∧
      (m n : ℝ) ≤ 2 * powerLevel C (x.powerStage A n (u-1)) (j n))
    (i : ℕ) (hi : i < u),
    let c := (1 + x.θ) * ((Fintype.card ι * d : ℕ) : ℝ)
    let y := fun n => x.powerStage A n i
    ∃ β L : ℝ, 0 < β ∧ β < 1 ∧ 0 < L ∧ L * β < a ∧
      (∀ w : ℕ, w ≤ u-i → a*c*w < L) ∧
      let D := fun t : ℝ => t ^ ((⌊Real.log 2 * t ^ β / Real.log t⌋₊ : ℝ) / L)
      let M := fun n => D (x.powerStage A n (j n))
      Tendsto (fun n => Real.log (D (y n)) / y n) atTop (𝓝 0) ∧
      Tendsto (fun n => (x.rowBits A 4 n i : ℝ) / Real.log (D (y n))) atTop (𝓝 0) ∧
      (1 ≤ i → Tendsto (fun n => Real.log (coeffHeight (x.f n)) /
        Real.log (D (y n))) atTop (𝓝 0)) ∧
      PaperScale m (fun n => ⌈M n⌉₊) ∧ Tendsto M atTop atTop ∧
      (∀ᶠ n in atTop, 40 * precision ((1 + x.θ / 2) * a / 2) (m n) ⌈M n⌉₊ ≤
        30 * ((m n : ℝ) * M n ^ ((1 + x.θ) * a))) ∧
      (∀ᶠ n in atTop, ‖aeval z (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n))‖ ≤
        (2 : ℝ) ^ (-40 * ((m n : ℝ) * M n ^ ((1 + x.θ) * a)))) := by
  intro ι K _ _ _ _ _ d u E z x small hd a A ha hA b C hb hscale j m hs i hi
  obtain ⟨β,L,hβ,hβ',hl,hg,hcost,hlim,hrows,hcoeff⟩ := x.layer_parameters hd ha hA i hi
  have hk : 1 ≤ ((Fintype.card ι * d : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card ι * d from Nat.mul_pos Fintype.card_pos hd)
  have fixed := Q484.Quant.n15BinaryLayerLimits x hA i hi hβ hl hlim hrows hcoeff
  have moving := Q484.Quant.n15BinaryMovingPaper x hk hA hb hscale hβ hβ' hl
    (j := j) (m := m) hs
  refine ⟨β,L,hβ,hβ',hl,hg,hcost,fixed.2.1,fixed.2.2.1,fixed.2.2.2,
    moving.1,moving.2,?_,?_⟩
  · exact (Q484.Quant.paper_precision_slack moving.2 ha x.ht).2.mono fun n h => h (m n)
  · filter_upwards [hs, Q484.Quant.n15BinaryPowerLevelBound small hb hk ha hA hβ hβ' hl hscale]
      with n h hbound
    exact (hbound (j n) h.1 (m n) h.2.1 h.2.2).2
