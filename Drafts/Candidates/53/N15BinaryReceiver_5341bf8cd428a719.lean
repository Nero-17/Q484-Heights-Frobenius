import Q484.QuantFull.Receiver
import N15BinaryMovingPaper
import N15BinaryPowerLevelBound
namespace Q484.Quant
open Q484.Quant Filter Q484.Scales Q484.Main Q484.Readout Q484.Tensor MvPolynomial
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem n15BinaryReceiver :
open Q484.Quant Filter Q484.Scales Q484.Main Q484.Readout Q484.Tensor MvPolynomial in
∀ {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] {r u : ℕ} {E : ℝ} {z : ι → K} {x : QuantitativeInput r u E z}
    (hs : x.SmallValue) (hr : 0 < r)
    {A C β L : ℝ} {b : ℕ} (hA : 1 ≤ A) (hb : 1 ≤ b) (hC : ScaleBound b u C)
    (hβ : 0 < β) (hβ' : β < 1) (hl : 0 < L)
    {j m : ℕ → ℕ} (hm : ∀ᶠ n in atTop, j n < u ∧
      powerLevel C (x.powerStage A n (u-1)) (j n) ≤ (m n : ℝ) ∧
      (m n : ℝ) ≤ 2 * powerLevel C (x.powerStage A n (u-1)) (j n)),
    let y := fun n => x.powerStage A n (j n)
    let D := fun n => ⌈y n ^ ((⌊Real.log 2 * y n ^ β / Real.log (y n)⌋₊ : ℝ) / L)⌉₊
    PaperScale m D ∧ ∀ t : ℝ, 0 < t → ∀ᶠ n in atTop,
      let P := (m n : ℝ) * (D n : ℝ) ^ t
      coeffHeight (x.f n) ≤ (m n : ℝ) ∧
      ‖aeval z (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n))‖ ≤ (2:ℝ)^(-40*P) ∧
      ∀ w : Fin (Fintype.card ι * r) → Letter ι,
        localPair 1 ((2:ℝ)^(-30*P)) (pureCoordinates _ (jetDirection ι K) w)
          (aeval z (jetTensor _ (fun i => (x.a n i : ℚ)) (jetDirection ι ℚ)
            (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)) w)) := by
  intro ι K _ _ _ _ _ r u E z x hs hr A C β L b hA hb hC hβ hβ' hl j m hm y D
  have hk : 1 ≤ ((Fintype.card ι * r : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card ι * r from Nat.mul_pos Fintype.card_pos hr)
  refine ⟨(n15BinaryMovingPaper x hk hA hb hC hβ hβ' hl hm).1, ?_⟩
  intro t ht
  have bound := n15BinaryPowerLevelBound hs hb hk ht hA hβ hβ' hl hC
  filter_upwards [hm, bound, (hs.receiver hr hA hb hC hβ hβ' hl hm).2 t ht] with n hn h old
  have hceil : D n ≤ ⌈stageD β L (y n)⌉₊ :=
    Nat.ceil_mono (h (j n) hn.1 (m n) hn.2.1 hn.2.2).1
  have hP : (m n : ℝ) * (D n : ℝ)^t ≤
      (m n : ℝ) * (⌈stageD β L (y n)⌉₊ : ℝ)^t :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hceil) ht.le)
      (Nat.cast_nonneg _)
  refine ⟨old.1, old.2.1.trans ?_, ?_⟩
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonpos_left hP (by norm_num : (-40:ℝ) ≤ 0))
  · intro w
    have hw := old.2.2 w
    exact ⟨hw.1, hw.2.1, hw.2.2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonpos_left hP (by norm_num : (-30:ℝ) ≤ 0)))⟩

end Q484.Quant
